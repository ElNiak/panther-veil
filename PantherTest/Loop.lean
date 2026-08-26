import Panther.Nct.Runtime.Loop
import PantherTest.Toy
import PantherTest.Udp

/-!
`Loop.run` end to end on the toy module, with a socket nobody talks to.

Nothing ever arrives on `ch`, so every idle draw spends its 5 ms and redraws, and every counted
iteration comes from the generation branch — which is exactly what the guard below pins: twenty
events, all `gen`, and a `per_action` entry for `step` that the solver actually sampled. The
codec is a constant failure and `outgoing` never emits, so neither the replay path nor the
`AR-17` round-trip re-check is reached; T5.4 covers those against a real peer.

What this run does **not** exercise is the disabled-redraw branch: `#gen_tester [step, noop]`
gives `Toy` two templates, `noop`'s carries no assertion at all and `step`'s constrains only its
own parameter, so neither action is ever disabled.

Booleans rather than counts: how many of the twenty events fell to `step` and how many to `noop`
is a function of the seed and of cvc5's model construction, so a guard on the split would pin the
solver rather than the loop.
-/

open Panther.Nct Panther.Nct.Runtime Std.Net

namespace PantherTest.Loop

/-- The `samples` count `metrics.json` (D21) records for the action named `wanted`, or `none` when
`per_action` carries no entry for it. (`action` itself is a Veil command keyword, so it cannot name
a parameter here.) -/
def perActionSamples (metrics : Lean.Json) (wanted : String) : Option Nat := do
  let entries ← (metrics.getObjVal? "per_action" >>= Lean.Json.getArr?).toOption
  let entry ← entries.find? fun e =>
    (e.getObjVal? "action" >>= Lean.Json.getStr?).toOption == some wanted
  (entry.getObjVal? "samples" >>= Lean.Json.getNat?).toOption

end PantherTest.Loop

open PantherTest.Loop PantherTest.Udp

/-- info: verdict pass twenty-iterations true all-gen true step-sampled true -/
#guard_msgs in
#eval show IO Unit from do
  let conn ← Conn.open (loopback 0)
  let ch ← Std.CloseableChannel.new (α := Datagram)
  let _ ← conn.startReceiver ch
  let out ← Loop.run Toy.nctModule {} conn ch (fun _ => none)
    (fun _ _ _ => .error "toy has no wire format")
    { seed := 42, iterations := 20, timeoutMs := 5000 }
  conn.stop
  let stepSampled := (perActionSamples out.metrics "step").any (fun n => decide (n ≥ 1))
  IO.println <|
    s!"verdict {out.verdict.tag} twenty-iterations {out.iterationsDone == 20} " ++
    s!"all-gen {out.log.events.all (·.dir == .gen)} step-sampled {stepSampled}"

/-!
### The harness-exception path

A `Conn` opened without a peer, against an `outgoing` that always emits: whichever action the
scheduler draws first reaches `conn.send`, which throws `Conn.send: no peer configured`
(`Panther/Nct/Runtime/Udp.lean`). `Loop.run` has to turn that into a `tester_bug` verdict carrying
D21-shaped metrics, instead of letting it escape and take the trace and the metrics with it.

Nothing is logged, because the event never went out. The iteration that threw contributes no
counter increments either — Lean rolls a `do` block's `let mut` updates back when an exception
escapes it — so what the guard pins is that `per_action` still carries an entry per template, not
that it counted a sample.
-/

/--
info: verdict tester_bug; done-0 true; no-events true; per-action-both true
reason: Conn.send: no peer configured
-/
#guard_msgs in
#eval show IO Unit from do
  let conn ← Conn.open (loopback 0)
  let ch ← Std.CloseableChannel.new (α := Datagram)
  let _ ← conn.startReceiver ch
  let out ← Loop.run Toy.nctModule {} conn ch (fun _ => some (ByteArray.mk #[0]))
    (fun _ _ _ => .ok [])
    { seed := 42, iterations := 20, timeoutMs := 5000 }
  conn.stop
  let bothEntries :=
    (perActionSamples out.metrics "step").isSome && (perActionSamples out.metrics "noop").isSome
  IO.println <|
    s!"verdict {out.verdict.tag}; done-0 {out.iterationsDone == 0}; " ++
    s!"no-events {out.log.events.isEmpty}; per-action-both {bothEntries}"
  IO.println s!"reason: {out.verdict.reason}"
