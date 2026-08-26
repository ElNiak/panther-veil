import Panther.Nct.Bind
import Panther.Nct.Sampler
import Panther.Nct.Oracle
import Panther.Nct.Trace
import Panther.Nct.Serdes
import Panther.Nct.Scheduler
import Panther.Nct.Runtime.Udp

/-!
# The main loop (Ivy parity, `ivy_to_cpp.py:7828-7900`)
Draw; an action ⇒ sample it (disabled ⇒ redraw, not counted) ⇒ execute-before-send ⇒ send ⇒ count;
the idle branch ⇒ wait ≤ 5 ms for a datagram ⇒ replay by tag ⇒ count. Verdicts per plan §4.3.
-/

namespace Panther.Nct.Runtime

open Std.Internal.IO.Async
open Lean (Json toJson)

/-- One run's knobs. -/
structure Config where
  /-- Seeds both the scheduler/sampler PRNG and every solver session, so a run replays from it. -/
  seed : Nat
  /-- How many events (generated or received) end the run. -/
  iterations : Nat
  /-- The run's deadline, in `Conn.nowMs` milliseconds. -/
  timeoutMs : Nat
  /-- Per-solver-query cap in milliseconds; `0` leaves the solver uncapped. -/
  queryTimeoutMs : Nat := 0
  /-- Print every `tester.log` line as it is logged (container logs). -/
  echo : Bool := false

/-- Per-action sampling accounting, one entry per `NctModule.templates` slot. -/
structure ActionCounters where
  /-- Draws the solver answered with a parameter tuple. -/
  samples : Nat := 0
  /-- Draws the solver reported disabled, which cost a redraw and no iteration. -/
  disabled : Nat := 0
  /-- Assumptions retracted across all of this action's samples. -/
  relaxations : Nat := 0
deriving Inhabited

/-- What one run leaves behind: its verdict, its trace, and its measurements. -/
structure Outcome (σ : Type) where
  /-- The run's verdict; `pass` when the loop ran to its iteration budget. -/
  verdict : Trace.Verdict
  /-- The trace, ready for `Trace.RunLog.writeArtifacts`. -/
  log : Trace.RunLog
  /-- Events counted, generated and received together. -/
  iterationsDone : Nat
  /-- `metrics.json` (D21). -/
  metrics : Json
  /-- The spec state the run ended in, absent only when the initializer produced none. -/
  finalState : Option σ

/-- `metrics.json` (D21).

`events_gen` and `events_recv` count *iterations*: one per generated event, one per datagram the
loop processed. `tester.log` instead carries one line per replayed **label**, and a codec is free to
turn one datagram into several, so `events_gen + events_recv` equals `RunLog.events.size` only for a
1:1 codec such as minip's. Compare the two when a codec fans out.
-/
def metricsJson (wallMs done gen recv : Nat)
    (per : Array (String × ActionCounters × Smt.SessionStats)) : Json :=
  Json.mkObj
    [ ("wall_ms", toJson wallMs), ("iterations", toJson done)
    , ("events_gen", toJson gen), ("events_recv", toJson recv)
    , ("per_action", Json.arr <| per.map fun (a, c, s) => Json.mkObj
        [ ("action", a), ("samples", toJson c.samples), ("disabled", toJson c.disabled)
        , ("relaxations", toJson c.relaxations), ("queries", toJson s.queries)
        , ("sat", toJson s.sat), ("unsat", toJson s.unsat), ("unknown", toJson s.unknown)
        , ("total_query_ms", toJson s.totalQueryMs), ("max_query_ms", toJson s.maxQueryMs) ]) ]

private def echoLast (cfg : Config) (log : Trace.RunLog) : IO Unit :=
  if cfg.echo then
    match log.events.back? with
    | some e => IO.println e.logLine
    | none => pure ()
  else pure ()

/-- Runs `M` against whatever is on the other end of `conn` until the iteration budget or the
deadline runs out, and reports the verdict, the trace and the metrics.

The module's `finalize` is **not** executed at exit: `mkLabel` only knows the actions
`#gen_tester` was given, so the loop has no label to run it with. Minip's is `pure ()`, so nothing
is lost today; a module with a load-bearing `finalize` would need it exported like any other
action.

Args:
  M: the module under test, as `#gen_tester` emitted it.
  th: the theory the run is parameterised by; bound into every session once (ruling R32).
  conn: the bound socket, whose clock is the run's clock (diary #20).
  ch: the channel `Conn.startReceiver` pushes datagrams into; the caller starts the receiver.
  outgoing: the wire bytes a generated label sends, or `none` for a label that stays internal.
  replay: the codec, from `(now_ms, source, bytes)` to the labels the datagram stands for.
  cfg: the run's knobs.

Returns:
  the run's `Outcome`, on every exit path — the iteration budget, the deadline, a verdict, or a
  harness exception. Session setup and each loop iteration run under `try`, so a throw from the
  binder, the solver or the socket becomes a `testerBug` verdict and the trace and metrics are
  still returned rather than lost with the exception. The iteration that threw contributes
  nothing: Lean rolls its `let mut` updates back, so its counter increments are dropped (the
  session's own query stats, held in a ref, are not).
-/
def Loop.run (M : NctModule ρ σ κ) (th : ρ) (conn : Conn) (ch : Std.CloseableChannel Datagram)
    (outgoing : κ → Option ByteArray)
    (replay : BitVec 64 → Std.Net.SocketAddressV4 → ByteArray → Except String (List κ))
    (cfg : Config) : IO (Outcome σ) := do
  let mut log ← Trace.RunLog.start
  let some st0 := M.init th
    | return { verdict := .testerBug "initializer produced no state", log, iterationsDone := 0,
               metrics := metricsJson 0 0 0 0 #[], finalState := none }
  let mut verdict : Option Trace.Verdict := none
  let mut sessions : Array Smt.Session := #[]
  -- A throw here rolls `sessions` back to empty, which is exactly what the metrics tail wants: it
  -- zips `sessions` against `templates`, so `per_action` comes out `#[]` when setup never finished.
  try
    let tm ← cvc5.Env.runIO cvc5.TermManager.new
    for t in M.templates do
      let s ← Smt.Session.create tm t.smt cfg.seed cfg.queryTimeoutMs
      Bind.bindTheory s t M th
      sessions := sessions.push s
  catch e =>
    verdict := some (.testerBug (toString e))
  let weights := M.templates.map (·.weight)
  let mut counters : Array ActionCounters := M.templates.map fun _ => {}
  let mut gen := mkStdGen cfg.seed
  let mut st := st0
  let mut done := 0
  let mut nGen := 0
  let mut nRecv := 0
  while verdict.isNone && done < cfg.iterations do
    -- Per iteration, not around the whole loop: Lean's `do` rolls `let mut` updates back to
    -- the scope entry when an exception escapes, so a single outer `try` would hand the
    -- handler an empty `log`. Scoped here, only the failing iteration's own updates are lost.
    try
      if (← conn.nowMs) ≥ cfg.timeoutMs then
        verdict := some .timeout
        break
      let (choice, g) := Scheduler.draw weights gen
      gen := g
      match choice with
      | some i =>
        let t := M.templates[i]!
        let some s := sessions[i]? | verdict := some (.testerBug "session index"); break
        let now ← conn.nowMs
        s.push
        let (res, g) ← try
            Bind.bindState s t M st true now
            Sampler.sample s t.paramSyms gen
          finally s.pop
        gen := g
        match res with
        | none => counters := counters.modify i fun c => { c with disabled := c.disabled + 1 }
        | some r =>
          counters := counters.modify i fun c =>
            { c with samples := c.samples + 1, relaxations := c.relaxations + r.relaxations }
          let some l := M.mkLabel t.action true (BitVec.ofNat 64 now) r.values
            | verdict := some (.testerBug s!"mkLabel rejected {repr r.values} for `{t.action}`")
              break
          match Oracle.runLabel M l th st with
          | .ok st' =>
            if let some bytes := outgoing l then
              -- Per-send round-trip re-check (AR-17): what we emit must replay.
              if let .error e := replay (BitVec.ofNat 64 now) conn.local bytes then
                verdict := some (.testerBug s!"outgoing bytes do not replay: {e}")
                break
              conn.send bytes
            st := st'
            log ← log.logGen (M.labelName l) (M.labelArgs l) (M.stateJson st')
            echoLast cfg log
            nGen := nGen + 1
            done := done + 1
          | .violation e _ =>
            verdict := some (.testerBug
              s!"sampled `{t.action}` violated {(M.assertionInfo e).getD (toString e)}")
          | .noSuccess =>
            verdict := some (.testerBug s!"sampled `{t.action}` has no successful outcome")
      | none =>
        let waited ← (show Async (Option (Option Datagram)) from do
          let sleep ← Selector.sleep 5
          Selectable.one #[
            Selectable.case ch.recvSelector (fun d => pure (some d)),
            Selectable.case sleep (fun _ => pure none)]).block
        match waited with
        | none => pure ()                                   -- 5 ms elapsed: redraw
        | some none => verdict := some (.testerBug "receiver closed the channel")
        | some (some d) =>
          let now := BitVec.ofNat 64 d.tMs
          match replay now d.src d.bytes with
          | .error e => verdict := some (.malformedWire s!"{Serdes.hex d.bytes}: {e}")
          | .ok labels =>
            for l in labels do
              match Oracle.runLabel M l th st with
              | .ok st' =>
                st := st'
                log ← log.logRecv (M.labelName l) (M.labelArgs l) (M.stateJson st')
                echoLast cfg log
              | .violation e failSt =>
                -- Ivy parity: one `tester.log` line per replayed label, the failing one included —
                -- it is the `<` line a `spec_violation` artifact is diagnosed from.
                log ← log.logRecv (M.labelName l) (M.labelArgs l) (M.stateJson failSt)
                echoLast cfg log
                verdict := some (.specViolation ((M.assertionInfo e).getD (toString e)))
                break
              | .noSuccess =>
                log ← log.logRecv (M.labelName l) (M.labelArgs l) (M.stateJson st)
                echoLast cfg log
                verdict := some (.testerBug s!"replayed `{M.labelName l}` has no outcome")
                break
            nRecv := nRecv + 1
            done := done + 1
    catch e =>
      verdict := some (.testerBug (toString e))
  let wallMs ← conn.nowMs
  let mut per : Array (String × ActionCounters × Smt.SessionStats) := #[]
  for t in M.templates, c in counters, s in sessions do
    per := per.push (t.action, c, ← s.getStats)
  return { verdict := verdict.getD .pass, log, iterationsDone := done,
           metrics := metricsJson wallMs done nGen nRecv per, finalState := some st }

end Panther.Nct.Runtime
