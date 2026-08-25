import Panther.Nct.Oracle
import Panther.Nct.Sampler
import Panther.Protocols.Minip.Spec

open Panther.Nct Panther.Nct.Smt

/-!
The M4b gate (task T4.2), part 1: the minip module's `#gen_tester` output, and what that output
means once the theory and the pre-state are bound.

All four exported actions carry a template. `ping_packet_event` and `client_send_event` guard on
the theory immutables `client_ep` / `server_ep` / `request_len`, so their enabledness formula names
`th.<f>`; ruling R32 (2026-08-25) makes those legitimate template symbols, tracked in
`ActionTemplate.theorySyms` and readable back through `NctModule.readTheoryField`. The theory is
constant for a whole run, so `bindTheory` runs **once** when the session is opened, where the state
is re-bound whenever the runtime moves on. See `docs/panther/port-diary.md` entry #19.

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
    s!"state {t.stateSyms.size}; theory {t.theorySyms.size}; " ++
    s!"gen {t.generatingSym}; now {t.nowSym}"

/-- The `(SMT symbol, field, sort)` triples of a template's theory slot, one line. -/
def showTheorySyms (t : ActionTemplate) : String :=
  String.intercalate ", " (t.theorySyms.toList.map fun (sym, f, s) => s!"{sym}->{f}:{showSort s}")

/-- Pins every theory symbol of `t` to its value in `th`.

Called once per session, before any sampling: the theory is fixed for a whole run, so unlike the
pre-state it never needs re-binding. The values are read back through
`Minip.nctModule.readTheoryField`, so the binding exercises the emitted metadata rather than a
hand-copied table.

Args:
  s: an open session over `t.smt`.
  t: the template whose theory symbols are to be pinned.
  theory: the theory instance to pin them to.

Raises:
  `IO.userError` if a template symbol is absent from the session, or if `readTheoryField` does not
  know a field the template names.
-/
def bindTheory (s : Session) (t : ActionTemplate) (theory : Minip.Theory) : IO Unit := do
  for (sym, field, _) in t.theorySyms do
    let some v := Minip.nctModule.readTheoryField theory field
      | throw <| IO.userError s!"nctModule.readTheoryField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))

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

/-- Draw `count` parameter tuples for `t` from one session with `th`, `st`, `generating` and `now`
bound. `none` means the sampler reported the action disabled. -/
def drawBound (t : ActionTemplate) (st : Minip.State Minip.FieldConcreteType) (generating : Bool)
    (now seed count : Nat) : IO (Option (List (Array Value))) := do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm t.smt seed
  bindTheory s t th
  bindState s t st generating now
  let mut gen := mkStdGen seed
  let mut out : List (Array Value) := []
  for _ in [0:count] do
    let (r, g) ← Sampler.sample s t.paramSyms gen
    gen := g
    match r with
    | some { values := vs, .. } => out := vs :: out
    | none => return none
  return some out.reverse

/-- `drawBound` for a template with exactly one `BitVec` parameter, projected to its value. -/
def drawNats (t : ActionTemplate) (st : Minip.State Minip.FieldConcreteType) (generating : Bool)
    (now seed count : Nat) : IO (Option (List Nat)) := do
  let some draws ← drawBound t st generating now seed count | return none
  let ns ← draws.mapM fun
    | #[.bv _ n] => pure n
    | vs => throw <| IO.userError s!"unexpected sample shape {repr vs}"
  return some ns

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

/-- Runs one sampled parameter tuple back through the spec: `mkLabel` rebuilds the label the values
stand for, and `replay` reports whether the spec accepts it. -/
def executeSample (actionName : String) (vals : Array Value)
    (st : Minip.State Minip.FieldConcreteType) : Except String String :=
  match Minip.nctModule.mkLabel actionName true 5 vals with
  | none => .error s!"mkLabel rejected {repr vals} for `{actionName}`"
  | some l => (replay l st).map fun _ => "ok"

end PantherTest.MinipTemplates

open PantherTest.MinipTemplates

/-!
### Snapshot

Four templates, one per exported action, each carrying the module's four theory immutables.
-/

/-- info: 4 templates -/
#guard_msgs in
#eval IO.println s!"{Minip.nctModule.templates.size} templates"

/--
info: th.client_ep->client_ep:bv48, th.server_ep->server_ep:bv48, th.ping_word->ping_word:bv32, th.request_len->request_len:bv16
-/
#guard_msgs in
#eval IO.println (showTheorySyms Minip.frame_ping_handle.template)

/--
info: action frame_ping_handle; params [data:bv32]; state 14; theory 4; gen generating; now now_ms
-/
#guard_msgs in
#eval IO.println (summarize Minip.frame_ping_handle.template)

/--
info: action frame_timestamp_handle; params [time:bv64]; state 14; theory 4; gen generating; now now_ms
-/
#guard_msgs in
#eval IO.println (summarize Minip.frame_timestamp_handle.template)

/--
info: action ping_packet_event; params [src:bv48, dst:bv48, tag:bv8, data:bv32, ts_time:bv64]; state 14; theory 4; gen generating; now now_ms
-/
#guard_msgs in
#eval IO.println (summarize Minip.ping_packet_event.template)

/--
info: action client_send_event; params [src:bv48, dst:bv48, end_:bv16]; state 14; theory 4; gen generating; now now_ms
-/
#guard_msgs in
#eval IO.println (summarize Minip.client_send_event.template)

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
(declare-const th.client_ep (_ BitVec 48))
(declare-const th.server_ep (_ BitVec 48))
(declare-const th.ping_word (_ BitVec 32))
(declare-const th.request_len (_ BitVec 16))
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
`client_send_event` is the template R32 unblocked outright: every one of its five `require`s is
unconditional, so the assertion mentions no `ite generating`, and three of the four theory symbols
carry a guard (`th.client_ep`, `th.server_ep`, `th.request_len`). `th.ping_word` is declared but
unmentioned — the same all-fields policy that declares every state field (R24), so a consumer
iterating `theorySyms` can bind them all without checking which the formula uses.
-/

/--
info: (set-logic ALL)
(declare-const st.ping_frame_pending Bool)
(declare-const st.timestamp_frame_pending Bool)
(declare-const st.queued_data_present Bool)
(declare-const st.queued_tag (_ BitVec 8))
(declare-const st.queued_data (_ BitVec 32))
(declare-const st.queued_ts_present Bool)
(declare-const st.queued_ts_time (_ BitVec 64))
(declare-const st.last_bp_ms (_ BitVec 64))
(declare-const st.current_time (_ BitVec 64))
(declare-const st.estimated_latency (_ BitVec 64))
(declare-const st.ping_data (_ BitVec 32))
(declare-const th.ping_word (_ BitVec 32))
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
(declare-const src (_ BitVec 48))
(declare-const st.ping_length (_ BitVec 16))
(declare-const st.ping_packet_finished Bool)
(declare-const th.client_ep (_ BitVec 48))
(declare-const th.request_len (_ BitVec 16))
(declare-const dst (_ BitVec 48))
(declare-const end_ (_ BitVec 16))
(declare-const st.ping_packet_end (_ BitVec 16))
(declare-const th.server_ep (_ BitVec 48))
(assert (not (not (and (= src th.client_ep) (and (= dst th.server_ep) (and (= st.ping_length st.ping_packet_end) (and (bvult st.ping_length end_) (and (bvule end_ th.request_len) (and (not (and (bvugt end_ st.ping_packet_end) st.ping_packet_finished)) (not false))))))))))
-/
#guard_msgs in
#eval IO.println Minip.client_send_event.template.smt

/-!
### Sampling with the theory and the pre-state bound

`frame_ping_handle`'s `require data = ping_data` under `generating` is the whole content of the
first guard: with `st.ping_data` pinned to `th.ping_word`, the only legal draw is the ping word
itself, however the proposal was randomized. `frame_timestamp_handle` is the state-dependent
case — disabled from `initState` (`timestamp_frame_pending` is false) and enabled after a ping,
where `require time = now_ms` forces the draw to `now_ms`.
-/

/--
info: ping-forced true; deterministic true; ts-from-init-disabled true; ts-after-ping-forced true
-/
#guard_msgs in
#eval show IO Unit from do
  let pingWord := (0x70696e67 : Nat)
  let ping ← drawNats Minip.frame_ping_handle.template initState true 5 42 20
  let again ← drawNats Minip.frame_ping_handle.template initState true 5 42 20
  let tsFromInit ← drawNats Minip.frame_timestamp_handle.template initState true 5 42 20
  match replay (.frame_ping_handle true 5 0x70696e67) initState with
  | .error e => IO.println s!"the ping step this test builds on failed: {e}"
  | .ok st1 =>
    let tsFromPing ← drawNats Minip.frame_timestamp_handle.template st1 true 5 42 20
    IO.println <|
      s!"ping-forced {ping == some (List.replicate 20 pingWord)}; " ++
      s!"deterministic {ping == again}; ts-from-init-disabled {tsFromInit.isNone}; " ++
      s!"ts-after-ping-forced {tsFromPing == some (List.replicate 20 5)}"

/-!
### Sampling the packet event (the R32 assertion)

`ping_packet_event` is the action the theory gap used to block outright, and the one the brief's
M4b evidence chain ends on. From `initState` both queue flags are false, so the action is disabled
and the sampler reports `none`. After the ping and the timestamp have been queued, every parameter
is forced: `tag`, `data` and `ts_time` by the queue contents, `src` and `dst` by the two theory
endpoints. The last claim closes the loop — the sampled tuple is handed back to `mkLabel` and
replayed against the spec, which accepts it.
-/

/-- info: packet-from-init-disabled true; packet-forced true; packet-executes ok -/
#guard_msgs in
#eval show IO Unit from do
  let expected : Array Value :=
    #[.bv 48 0x0a0000014deb, .bv 48 0x0a000002115f, .bv 8 1, .bv 32 0x70696e67, .bv 64 5]
  let packetT := Minip.ping_packet_event.template
  let fromInit ← drawBound packetT initState true 5 42 20
  match replay (.frame_ping_handle true 5 0x70696e67) initState with
  | .error e => IO.println s!"step 1 failed: {e}"
  | .ok st1 =>
    match replay (.frame_timestamp_handle true 5 5) st1 with
    | .error e => IO.println s!"step 2 failed: {e}"
    | .ok st2 =>
      let fromSt2 ← drawBound packetT st2 true 5 42 20
      let executed := match fromSt2 with
        | some (vals :: _) => match executeSample "ping_packet_event" vals st2 with
          | .ok r => r
          | .error e => e
        | _ => "no sample"
      IO.println <|
        s!"packet-from-init-disabled {fromInit.isNone}; " ++
        s!"packet-forced {fromSt2 == some (List.replicate 20 expected)}; " ++
        s!"packet-executes {executed}"

/-!
### Sampling the client's send event

`client_send_event`'s window is `ping_length < end_ ≤ request_len`, and from `initState` that is
`0 < end_ ≤ 4`. Both endpoints are forced by the theory. The claim is membership rather than an
exact draw: the solver is free to pick any of the four, and which one it picks is a function of
the seed and of cvc5's model construction, not of the spec.
-/

/-- info: send-in-range true; send-executes ok -/
#guard_msgs in
#eval show IO Unit from do
  let sendT := Minip.client_send_event.template
  let draws ← drawBound sendT initState true 5 42 20
  let inRange := match draws with
    | none => false
    | some ds => ds.length == 20 && ds.all fun
      | #[.bv 48 s, .bv 48 d, .bv 16 e] =>
        s == th.client_ep.toNat && d == th.server_ep.toNat && 0 < e && e ≤ 4
      | _ => false
  let executed := match draws with
    | some (vals :: _) => match executeSample "client_send_event" vals initState with
      | .ok r => r
      | .error e => e
    | _ => "no sample"
  IO.println s!"send-in-range {inRange}; send-executes {executed}"

/-!
### The executable exchange (ruling R30)

Ruling R30 dropped `sat trace [ping_exchange]` from the spec — upstream `veil_bmc` cannot destruct
`BitVec` state fields (port diary #17) — and moved the non-vacuity evidence here. Three steps
carry the ping from the application through the frame queue and out as a packet, and the fourth
is the negative control: the same packet with the wrong source endpoint is a violation, at the
`require src = client_ep` that rejects it.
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
