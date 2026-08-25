import Panther.Nct.Oracle
import Panther.Nct.Sampler
import Panther.Protocols.Minip.Spec

open Panther.Nct Panther.Nct.Smt

/-!
The M4b gate (task T4.2), part 1: the minip module's `#gen_tester` output, and what that output
means once the pre-state is bound.

**Two of the four exported actions have no template here.** `#gen_tester` rejects
`ping_packet_event` and `client_send_event`: both guard on theory immutables (`client_ep`,
`server_ep`, `request_len`), so their enabledness formula names `th.<f>`, and the elaborator tracks
only `st.`-prefixed mutables. Both rejection strings are recorded verbatim above the invocation in
`Panther/Protocols/Minip/Spec.lean`, and the mechanism in `docs/panther/port-diary.md` entry #19.
Consequently the packet-sampling assertion the task brief specified — `tag = 1`, `data`, `ts_time`
*drawn* from `ping_packet_event`'s template — is **absent from this file**, because there is no
template to draw from. The exchange it was part of is here in full: `Oracle.runLabel` replays a
label against the extracted semantics and needs no template at all.

The pre-state is written out as `initState` rather than taken as `default`. The type default zeroes
every field, but `after_init` ends with `ping_data := ping_word`, so `default` would quietly test
the `ping_data = 0` case and the ping sampler would draw `0` instead of the ping word.
-/

namespace PantherTest.MinipTemplates

/-- Concrete theory values for the tests: two distinct endpoints, the ASCII word `ping` as the
payload, and a four-byte request. -/
def th : Minip.Theory :=
  { client_ep := 0x0a0000014deb, server_ep := 0x0a000002115f,
    ping_word := 0x70696e67, request_len := 4 }

/-- The post-`after_init` state, field for field as `Minip`'s `after_init` block sets it, with
`ping_data` carrying `th.ping_word`. -/
def initState : Minip.State Minip.FieldConcreteType :=
  { ping_frame_pending := false, timestamp_frame_pending := false,
    queued_data_present := false, queued_tag := 0, queued_data := 0,
    queued_ts_present := false, queued_ts_time := 0, last_bp_ms := 0,
    current_time := 0, estimated_latency := 0, ping_length := 0,
    ping_packet_end := 0, ping_packet_finished := false, ping_data := th.ping_word }

/-- A width-stable one-word rendering of an `ArgSort`, so the metadata guards cannot break on
`Repr`'s line wrapping. -/
def showSort : ArgSort → String
  | .bool => "bool"
  | .bv w => s!"bv{w}"
  | .enum c => s!"enum{c}"

/-- One line naming everything `#gen_tester` decided the sampler must pin for an action. -/
def summarize (t : ActionTemplate) : String :=
  let params := t.paramSyms.toList.map fun p => s!"{p.name}:{showSort p.sort}"
  s!"action {t.action}; params [{String.intercalate ", " params}]; " ++
    s!"state {t.stateSyms.size}; gen {t.generatingSym}; now {t.nowSym}"

/-- Pins every pre-state symbol of `t` to its value in `st`, plus `generating` and `now_ms`.

The field values are read back through `Minip.nctModule.readField`, so the binding exercises the
emitted metadata rather than a hand-copied table. Asserted at the solver's base scope, so the
bindings outlive the push/pop `Sampler.sample` does around each proposal.

Args:
  s: an open session over `t.smt`.
  t: the template whose symbols are to be pinned.
  st: the pre-state to pin them to.
  generating: the value for the template's `generating` symbol.
  now: the value for the template's `now_ms` symbol.

Raises:
  `IO.userError` if a template symbol is absent from the session, or if `readField` does not know a
  field the template names.
-/
def bindState (s : Session) (t : ActionTemplate) (st : Minip.State Minip.FieldConcreteType)
    (generating : Bool) (now : Nat) : IO Unit := do
  for (sym, field, _) in t.stateSyms do
    let some v := Minip.nctModule.readField st field
      | throw <| IO.userError s!"nctModule.readField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))
  s.assert (← s.mkEq (← s.sym! t.generatingSym) (← s.mkValue (.bool generating)))
  s.assert (← s.mkEq (← s.sym! t.nowSym) (← s.mkValue (.bv 64 now)))

/-- Draw `count` values for the single free parameter of `t`, from one session with `st`,
`generating` and `now` bound. `none` means the sampler reported the action disabled. -/
def drawBound (t : ActionTemplate) (st : Minip.State Minip.FieldConcreteType) (generating : Bool)
    (now seed count : Nat) : IO (Option (List Nat)) := do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm t.smt seed
  bindState s t st generating now
  let mut gen := mkStdGen seed
  let mut out : List Nat := []
  for _ in [0:count] do
    let (r, g) ← Sampler.sample s t.paramSyms gen
    gen := g
    match r with
    | some { values := #[.bv _ n], .. } => out := n :: out
    | some { values := vs, .. } => throw <| IO.userError s!"unexpected sample shape {repr vs}"
    | none => return none
  return some out.reverse

/-- Replays one label from `st`, rendering a violation as the procedure-name segment of the site
`assertionInfo` resolves it to. The `line:column` tail is dropped on purpose: it moves whenever
anything above the action in `Spec.lean` moves, and is not what these guards pin. Which `require`
fired is instead established by construction — the exchange below runs two packets differing only
in `src`. -/
def replay (l : Minip.Label) (st : Minip.State Minip.FieldConcreteType) :
    Except String (Minip.State Minip.FieldConcreteType) :=
  match Oracle.runLabel Minip.nctModule l th st with
  | .ok st' => .ok st'
  | .violation e _ =>
    .error (((Minip.nctModule.assertionInfo e).getD "?").splitOn ":" |>.headD "?")
  | .noSuccess => .error "noSuccess"

end PantherTest.MinipTemplates

open PantherTest.MinipTemplates

/-!
### Snapshot

Two templates, not four — see the note at the top of the file.
-/

/-- info: 2 templates -/
#guard_msgs in
#eval IO.println s!"{Minip.nctModule.templates.size} templates"

/-- info: action frame_ping_handle; params [data:bv32]; state 14; gen generating; now now_ms -/
#guard_msgs in
#eval IO.println (summarize Minip.frame_ping_handle.template)

/-- info: action frame_timestamp_handle; params [time:bv64]; state 14; gen generating; now now_ms -/
#guard_msgs in
#eval IO.println (summarize Minip.frame_timestamp_handle.template)

/--
info: (set-logic ALL)
(declare-const st.timestamp_frame_pending Bool)
(declare-const st.queued_data_present Bool)
(declare-const st.queued_tag (_ BitVec 8))
(declare-const st.queued_data (_ BitVec 32))
(declare-const st.queued_ts_present Bool)
(declare-const st.queued_ts_time (_ BitVec 64))
(declare-const st.last_bp_ms (_ BitVec 64))
(declare-const st.current_time (_ BitVec 64))
(declare-const st.estimated_latency (_ BitVec 64))
(declare-const st.ping_length (_ BitVec 16))
(declare-const st.ping_packet_end (_ BitVec 16))
(declare-const st.ping_packet_finished Bool)
(declare-const now_ms (_ BitVec 64))
(declare-const generating Bool)
(declare-const st.ping_data (_ BitVec 32))
(declare-const st.ping_frame_pending Bool)
(declare-const data (_ BitVec 32))
(assert (not (ite generating (=> (= data st.ping_data) (=> (distinct st.ping_frame_pending true) false)) (=> (distinct st.ping_frame_pending true) false))))
-/
#guard_msgs in
#eval IO.println Minip.frame_ping_handle.template.smt

/-!
### Sampling with the pre-state bound

`frame_ping_handle`'s `require data = ping_data` under `generating` is the whole content of the
first guard: with `st.ping_data` pinned to `th.ping_word`, the only legal draw is the ping word
itself, however the proposal was randomized. `frame_timestamp_handle` is the state-dependent
case — disabled from `initState` (`timestamp_frame_pending` is false) and enabled after a ping,
where `require time = now_ms` forces the draw to `now_ms`.
-/

/-- info: ping-forced true; deterministic true; ts-from-init-disabled true; ts-after-ping-forced true -/
#guard_msgs in
#eval show IO Unit from do
  let pingWord := (0x70696e67 : Nat)
  let ping ← drawBound Minip.frame_ping_handle.template initState true 5 42 20
  let again ← drawBound Minip.frame_ping_handle.template initState true 5 42 20
  let tsFromInit ← drawBound Minip.frame_timestamp_handle.template initState true 5 42 20
  match replay (.frame_ping_handle true 5 0x70696e67) initState with
  | .error e => IO.println s!"the ping step this test builds on failed: {e}"
  | .ok st1 =>
    let tsFromPing ← drawBound Minip.frame_timestamp_handle.template st1 true 5 42 20
    IO.println <|
      s!"ping-forced {ping == some (List.replicate 20 pingWord)}; " ++
      s!"deterministic {ping == again}; ts-from-init-disabled {tsFromInit.isNone}; " ++
      s!"ts-after-ping-forced {tsFromPing == some (List.replicate 20 5)}"

/-!
### The executable exchange (ruling R30)

Ruling R30 dropped `sat trace [ping_exchange]` from the spec — upstream `veil_bmc` cannot destruct
`BitVec` state fields (port diary #17) — and moved the non-vacuity evidence here. Three steps
carry the ping from the application through the frame queue and out as a packet, and the fourth
is the negative control: the same packet with the wrong source endpoint is a violation, at the
`require src = client_ep` that rejects it. That guard is the very one whose theory constant blocks
template emission, so it is checkable on replay even though it is not samplable.
-/

/--
info: 1 pending true tag 1 data 1885957735; 2 ts true time 5; 3 ok cleared true; 4 ping_packet_event
-/
#guard_msgs in
#eval show IO Unit from do
  let render : Except String (Minip.State Minip.FieldConcreteType) → String
    | .ok _ => "ok"
    | .error e => e
  match replay (.frame_ping_handle true 5 0x70696e67) initState with
  | .error e => IO.println s!"step 1 failed: {e}"
  | .ok st1 =>
    match replay (.frame_timestamp_handle true 5 5) st1 with
    | .error e => IO.println s!"step 2 failed: {e}"
    | .ok st2 =>
      let good := replay (.ping_packet_event true 5 th.client_ep th.server_ep 1 0x70696e67 5) st2
      let bad := replay (.ping_packet_event true 5 0 th.server_ep 1 0x70696e67 5) st2
      let cleared := match good with
        | .ok st3 => !st3.queued_data_present && !st3.queued_ts_present
        | .error _ => false
      IO.println <|
        s!"1 pending {st1.ping_frame_pending} tag {st1.queued_tag.toNat} " ++
        s!"data {st1.queued_data.toNat}; 2 ts {st2.queued_ts_present} " ++
        s!"time {st2.queued_ts_time.toNat}; 3 {render good} cleared {cleared}; " ++
        s!"4 {render bad}"
