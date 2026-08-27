# Port diary — Ivy NCT specs to Veil

Running log of every construct that did not port one-to-one from the Ivy models to Veil, so the
spike's conclusions stay traceable to the evidence that produced them.

| # | Ivy construct | Veil construct / gap | Evidence |
|---|---|---|---|
| 0 | Action parameter of an unbounded numeric sort (`nat`) | **Not supported.** A `veil module` action parameter type must have `Veil.Enumeration` and `Veil.FinEncodableInjOnly` instances, because `#gen_spec` derives both for the module's generated `Label` inductive. `Nat` has neither, and cannot (both instances enumerate the type); convention: BitVec/Bool/enum parameters only (never `Nat`, `UInt8`, `Option`, or a structure). | `PantherTest/ProbeNatEnumeration.lean` module `ProbeNat`, outcome frozen with `#guard_msgs` |
| 0b | Action parameter of a fixed-width numeric sort (`bv[64]`, e.g. `now_ms`) | **Supported inline as `BitVec 64`** since the fork's fix to `typeExprToSyntax` (decision R13 below); before it, every inline `BitVec k` was rejected for a syntactic reason, at any `k`. Requires `Veil.FinEncodable (BitVec n)`, which upstream Veil does not ship — supplied by `Panther/Nct/Instances.lean`. Separately, and *independently of how the type is spelled*, `Label`'s cardinality is the product of its parameters' cardinalities: `2 ^ 64` for a single `BitVec 64` parameter. That bounds which **tools** apply, not which types are legal. **Scope corrected by #0c: as first measured here, "supported inline as `BitVec 64`" held only while the action's `Label` constructor had a single field and the `Label` a single constructor — true of this row's probes and of no action written to the D17 convention. Ruling R20 extended the handler fix to cover every arity, so the inline spelling now holds unconditionally; see #0c.** | `PantherTest/ProbeNatEnumeration.lean` module `ProbeBv64` (`#gen_spec` bare, label card pinned by `#guard_msgs in #eval`); `Veil/Frontend/DSL/State/Types.lean` `typeExprToSyntax`; `Veil/Core/Tools/ModelChecker/Concrete/Core.lean:105`, `:118` |
| 0c | Two or more action parameters where at least one has a fixed-width numeric sort — i.e. **every** action written to the D17 convention, since `(generating : Bool) (now_ms : bv[64])` already makes two | **Supported inline as a plain `BitVec k`** since ruling R20 completed the `typeExprToSyntax` fix (commit `977a658`). Before it, a plain `BitVec 64` elaborated its width to `@OfNat.ofNat ℕ 64 (instOfNatNat 64)`, which the handler re-rendered *without* `@`, landing `ℕ` in the explicit raw-literal slot; T0.3 had covered raw literals only. The rendered field-type syntax is computed-but-discarded when a constructor has one field and the `Label` one constructor, which is why entry #0b's single-parameter probes did not expose it. **Convention: plain inline `BitVec k`.** The interim `BitVec (nat_lit k)` spelling is withdrawn. Corrects #0b's scope; #0b's measurements stand as written. | `PantherTest/ProbeNatEnumeration.lean` module `ProbeBvArity` (two actions, one with three fields, `#gen_spec` bare); `PantherTest/Toy.lean` (`step`/`noop`); `Veil/Frontend/DSL/State/Types.lean:768` `typeExprToSyntax`, `:804` `mkLocalEncodeSyntax`, `:792` `mkCtorCardSyntax` |
| 1 | Ivy's per-action generator loop, ported as an in-process cvc5 session (`Panther/Nct/Smt/Session.lean`) | **Supported**, but the `InputParser` incremental idiom does not terminate on `InputParser.isDone`, and three lean-cvc5 signatures differ from what the task brief assumed. Bit-vector values decode through `Term.getBitVectorValue` base 2; the printed-term fallback is dead weight for bitvectors. Full detail below. | `PantherTest/Session.lean` (`#guard_msgs in #eval`, pinned to `sat 5`); `.lake/packages/cvc5/cvc5.lean:579`, `:2191`, `:2602`, `:2620`, `:1652`, `:1660`, `:2644`; `.lake/packages/cvc5/cvc5Test/Unit/ApiInputParser.lean:56-62`, `:87-107`; `.lake/packages/smt/Smt/Reconstruct.lean:271-278` |
| 2 | toy sampler latency | **0.064 ms/sample** — 64 ms for 1000 `Sampler.sample` calls against `PantherTest.Toy.stepTemplate`, one parameter (`step_v : BitVec 4`), one long-lived session, seed 42, on arm64 (Apple Silicon, Darwin 25.6.0). 302 of the 1000 draws needed one unsat-core relaxation, against a theoretical 5/16 = 31.25% of proposals landing outside the `require`. | `PantherTest/Sampler.lean` final `#eval` (unguarded); the `latency …` line the build log prints for it |
| 3 | An Ivy action with an empty body, `action noop {}` | **Must be written `{ pure () }`.** Veil's `procedureDefinition` is `procedureKind ident (explicitBinders)? "{" doSeq "}"`, and a `doSeq` cannot be empty, so a literal `{ }` does not parse: `unexpected token '}'; expected '{' or spec`. `{ pure () }` is the in-tree idiom for a no-op procedure. | `PantherTest/Toy.lean` action `noop`; `Veil/Frontend/DSL/Module/Syntax.lean:252`; `VeilTest/Regression/FalseInvariant.lean:23-25` |
| 4 | D17's leading `(generating : Bool) (now_ms : bv[64])` on an action whose body reads neither | **Legal, but structurally unused-variable-warning bait** — two warnings per action, since those parameters are consumed by the tester runtime and not by the body. Convention: suppress the linter rather than invent a use. `set_option linter.unusedVariables false in` immediately before the action is the tight form and is verified to elaborate ahead of a `veil module` action; a single file-wide `set_option linter.unusedVariables false` is acceptable in test modules. Rejected alternative: making the parameters used (e.g. `require generating → …`), which desyncs the module's precondition from the emitted template, whose assertion is unconditional. | `PantherTest/Toy.lean` (file-wide form); measured both ways — without either form, `#gen_spec` on a two-action module reports `unused variable generating` and `unused variable now_ms`; with the scoped form, no diagnostic at all |
| 5 | Ivy's generator has no per-query accounting, and `gen::solve` folds `unknown` into success (`if (res != z3::unsat) break;`) | **Session-level `SessionStats`** (ruling R21). Every `Session.checkSatAssuming` is timed with `IO.monoMsNow` and tallied into `queries`/`sat`/`unsat`/`unknown`/`totalQueryMs`/`maxQueryMs`, read back with `Session.getStats`. `Sampler.sample` keeps returning `none` on `unknown` (plan §4.3) — the counter is what makes "the solver gave up" distinguishable from "the action is disabled", and `unknown` is *counted*, never silently retried. `Session.create` takes an optional trailing `queryTimeoutMs`, which sets cvc5's `tlimit-per` (milliseconds) when non-zero. | `Panther/Nct/Smt/Session.lean` (`SessionStats`, `Session.checkSatAssuming`, `Session.getStats`, `Session.create`); `PantherTest/Sampler.lean` `runWithStats` + its `#guard_msgs`; prose below |
| 6 | Ivy's per-action generator template — the enabledness formula `gen::solve` asserts once and then samples against | **`#gen_tester` emits it through Veil's own discharge pipeline** (M2 template route, plan D16): the `veil_bmc` tactic prefix on `∀ th st params, ¬ (¬ act.ext.wp ⊤ ⊥ th st)` — `sat trace`'s polarity, so lean-smt's query asserts the enabledness — then lean-smt's `Preprocess.applySteps` with the context's propositions as hints (what `veil_smt` does) and `Query.generateQuery`, printed with `Command.cmdsAsQuery`. Three measured departures from a verbatim `elabVeilBmc`: the action's `ext.wp` joins the first simp set; the private nonempty-inference step is dropped; `veil_destruct only [Theory, State]`. lean-smt declares only what the formula mentions, so unmentioned state fields / `generating` / `now_ms` / parameters get explicit `declare-const`s; its normaliser re-binds mentioned `Bool` locals as `Prop`s under fresh names, undone through `Result.map`. Symbol names: state field `f` ↦ `st.f`, parameters ↦ their own names. Must run inside the module block, after `#gen_spec`. The companion `nctModule.exec` runs a label through an **internal-mode** extraction of its action (ruling R27), where a failed `require` raises `assertionFailure exId` instead of pruning the path. Full detail below. | `Panther/Nct/Elab/GenTester.lean`; `Veil/Frontend/DSL/Tactic.lean:1328` (`elabVeilBmc`), `:872-882` (`mkVeilSmtTactic`: hints = `getPropsInContext`, `embedBool := !trust`), `:140`/`:458` (`veil_destruct only`), `:1157` (`elabVeilIntros`); `Veil/Frontend/DSL/Action/Extract.lean:231` (`specializeAndExtractSingle`), `:250-255` (`specializeAndExtractInternalMode`), `:339-344` (`require_VeilM`), `:377-381` (`getExecutionOutcome`), `:398` (`extractAllOutcomes`); `Veil/Frontend/DSL/Action/Semantics/WP.lean:31-39` (`require`/`ensure` per mode); `Veil/Frontend/DSL/Infra/EnvExtensions.lean:70`; `.lake/packages/smt/Smt/Tactic/Smt.lean:146-200`; `Smt/Preprocess/Basic.lean:15-40`; `Smt/Preprocess/Normalize.lean:16`; `Smt/Translate/Query.lean:135-146`, `:250`; `Smt/Translate/Commands.lean:17`, `:76` |
| 9 | The two-frame send queue: `function queued_frames : frame.arr` + `function num_queued_frames : frame.idx` (`ping_frame.ivy:41-42`), appended by `enqueue_frame` (`ping_frame.ivy:132-135`), consumed by `require num_queued_frames = 2; require pkt.payload = queued_frames` (`ping_packet.ivy:31-33`) | **Ported as two fixed scalar slots**, no array and no array quantifier: `queued_data_present` / `queued_tag` / `queued_data` hold the ping-or-pong frame, `queued_ts_present` / `queued_ts_time` hold the timestamp frame. `ping_packet_event` requires both slots present, matches its `tag` / `data` / `ts_time` parameters against them, and clears both. Faithful because Ivy's queue holds exactly those two frames whenever a packet goes out (`num_queued_frames = 2`), and it avoids the measured array-quantifier generation cost. The frame tag byte (ping `0x01`, pong `0x02`, timestamp `0x03` — `ping_frame.ivy:13,21,29`) is explicit only in the first slot; the timestamp slot's `0x03` is implicit in `queued_ts_*`. The plan called this diary #1. | `Panther/Protocols/Minip/Spec.lean` state block and `ping_packet_event` |
| 10 | Ivy sort widths: `ip.endpoint = struct {protocol, addr : bv[32], port : bv[16], interface}` (`ivy/include/1.7/ip.ivy:14-27`), `type milliseconds` uninterpreted (`ping_types.ivy:110`), `instance stream_pos : unbounded_sequence` with `interpret byte -> bv[8]` and `instance stream_data : array(stream_pos,byte)` (`ping_byte_stream.ivy:11-21`), payload pinned to four bytes by `require f.data.end = 4` (`ping_frame.ivy:74`) | **Every sort becomes a fixed-width `BitVec`**, since unbounded sorts have no legal spelling (entry #0): endpoints `BitVec 48` = `addr ‖ port`, dropping `protocol` and `interface` because the client behavior only ever compares endpoints for equality; `milliseconds` `BitVec 64`; `stream_pos` `BitVec 16` (`ping_length`, `ping_packet_end`, `request_len`); the four-byte payload `BitVec 32`, which is also why `require f.data.end = 4` has no counterpart — it is structural in the port; frame tag `BitVec 8`. The plan called this diary #2. | `Panther/Protocols/Minip/Spec.lean` state block |
| 11 | `time_api.c_timer.now_millis` and `.now_millis_last_bp` (`ping_frame.ivy:69,94,116-119`) — host timer reads | **The leading `now_ms : BitVec 64` parameter (D17) plus a `last_bp_ms` state field.** `current_time := now_ms - last_bp_ms; last_bp_ms := now_ms` reproduces `now_millis_last_bp` breakpoint-relatively; `estimated_latency := now_ms - time` reproduces `now_millis - f.time`. Ivy's `f.time := time_api.c_timer.now_millis` under `_generating` is a *write into the frame being generated*, which has no Veil counterpart (parameters are immutable); it becomes `require time = now_ms`, so the sampler picks the value and the `require` pins it — same enabled set, and the emitted tester template carries the constraint. The plan called this diary #3. | `Panther/Protocols/Minip/Spec.lean` `frame_ping_handle`, `frame_pong_handle`, `frame_timestamp_handle` |
| 12 | Three `while` loops: the newline scan in `client_send_event` (`ivy_ping_client_behavior.ivy:67-72`), the byte copy in `after app_send_event` (`ping_application.ivy:26-33`), and the packet/frame dispatch in `ping_endpoint.behavior` (`ping_endpoint.ivy:49-62`) | **All three removed.** The first two segment a byte stream; with the payload a single `BitVec 32` word there is nothing to scan or copy, so `client_send_event` keeps only its `require`s and the two writes it ends with. The third is the tester's own receive dispatch, which the Veil port delegates to the runtime — each frame arrives as its own action call — leaving `finalize` a no-op (`{ pure () }`, entry #3). Consequence to keep in view: `require val ~= 0 -> data.value(idx) = val` (`ping_application.ivy:30`), the interval-consistency check inside loop 2, is *not* modelled; it has no meaning for a single constant word. The plan called this diary #4. **Related, and the only unported monitor on a ported action: `ping_shim_client.ivy:6` (`after ping_packet_event`) carries no `require` at all — under `_generating` it serialises the packet and calls `net.send`. It is pure I/O, so it moves to the runtime shim (T4.4 / T5.x), not to the spec; no enabledness is lost by omitting it.** | `Panther/Protocols/Minip/Spec.lean` `client_send_event`, `finalize`; `ping_shim_client.ivy:6-14` (read: no `require`, `net.send` under `_generating`) |
| 13 | `tls_api.id` (`minip_locale.ivy:12-14`) and the four id↔endpoint helpers `tls_id_to_src` / `tls_id_to_dst` / `dst_tls_id` / `src_tls_id` (`ivy_ping_client_behavior.ivy:22-40`) | **Dropped.** MiniP runs unencrypted (`minip_locale.ivy:9-11`); `tls_api.id` is only a connection tag distinguishing the two endpoints, and the port distinguishes them directly by the `client_ep` / `server_ep` immutables, so all four helpers collapse to identity maps carrying no state. The plan called this diary #5. | `Panther/Protocols/Minip/Spec.lean` theory block |
| 14 | `var http_request : stream_data` with `instance http_request_file : binary_input_file(stream_data,cid)` read in `after init` (`ivy_ping_client_behavior.ivy:43-49`), bounding `client_send_event` via `end <= http_request.end` | **Dropped; no file I/O at spec level.** The only property of the file the behavior uses is its length, so the immutable `request_len : BitVec 16` replaces `http_request.end` and `require end_ ≤ request_len` replaces the bound. The payload likewise becomes the immutable `ping_word`, assigned to `ping_data` in `after_init`, replacing `ping_data.resize`/`set` (`ping_application.ivy:21-31`). The plan called this diary #6. | `Panther/Protocols/Minip/Spec.lean` `after_init`, `client_send_event` |
| 15 | `set_option … in` immediately before a registry-mutating Veil command (an `action`, or `#gen_spec`) | **Silently detaches the command from the module — this corrects entry #4.** Measured: on a two-action module whose second action carries `set_option linter.unusedVariables false in`, the trace query fails with `action 'scoped_act' not found. Available: #[plain]`; with the scoped form on the *only* action, `#gen_spec` warns `you have not defined any actions for this specification; did you forget?`. The same mechanism hits commands: `set_option veil.smt.timeout 20 in #gen_spec` (which the T4.1 brief prescribed) leaves the following `sat trace` reporting `The specification of module Minip has not been finalized. Please call #gen_spec first!`. Entry #4's "with the scoped form, no diagnostic at all" was no diagnostic *because there was no action* — a false pass. Convention: file-wide `set_option`, as `PantherTest/Toy.lean` already does; any module written to the scoped form is silently missing actions and must be re-checked. | `lake env lean` probes (two-action module; single-action module); `Panther/Protocols/Minip/Spec.lean` (file-wide form, bare `#gen_spec`) |
| 16 | An assignment whose right-hand side is a bare numeric literal — Ivy's `ping_pos := 0` (`ping_application.ivy:12-14`, whose `after init` initialises `ping_pos` and `ping_packet_finished` and **nothing else**) | **Must be ascribed: `queued_tag := (0 : BitVec 8)`.** Attribution corrected 2026-08-25: this row previously cited `ping_packet_end := 0` as the second literal assignment at those lines. Ivy never initialises `ping_packet_end` — its only assignment is `ping_packet_end := end` (`ping_application.ivy:34`), so at Ivy's `init` the field holds whatever `stream_pos`'s default is. The Veil port initialises it explicitly (`ping_packet_end := (0 : BitVec 16)`), which is a *deliberate* strengthening — `client_send_event`'s `require ping_length = ping_packet_end` reads it before any write — not a transcription of an Ivy line. Without the ascription the module fails to elaborate with `Error in action initializer: mvar(s) exist in the elaborated expression. Consider adding more type annotations.` (and the same per action): the RHS is elaborated without the field's type as the expected type, so `OfNat`'s width metavariable is never solved. Literals in comparison or argument position need nothing — `queued_tag = 0x01` in the invariant and `current_time < 3000` in `frame_pong_handle` both take their type from the other side. | `Panther/Protocols/Minip/Spec.lean` `after_init` and the frame handlers; error text measured on the unascribed version |
| 17 | A `BitVec`-valued **state field** in a module carrying a `sat`/`unsat trace` query | **Blocks the trace query (M4a gate blocker, T4.1).** `veil_bmc` (`Veil/Frontend/DSL/Tactic.lean:1334`), the tactic the trace discharger elaborates, calls bare `veil_destruct`, which destructs *every* structure-typed hypothesis. `BitVec` is a structure, so each field is shredded into `BitVec.mk (Fin.mk val isLt)` and the `isLt` proof becomes a context hypothesis that appears inside the goal; lean-smt's `Preprocess.embedding` (Nat→Int, via `Int.toNat_of_nonneg`) then cannot build its congruence proof and the query dies with `Application type mismatch: … implies_congr_ctx (Eq.refl (f ≥ 0)) …, but is expected to have type f ≥ 0 → ?q₁ = ?q₂`. `BitVec` action *parameters* are unaffected, and so is `#gen_spec` (both measured under `lake build`); `#check_invariants` looked unaffected too, but only under `lake env lean`, so treat it as unverified — see the methodological note in the prose entry. See the prose entry below for the reproducer, the candidate fix, and what is still unverified. | `Panther/Protocols/Minip/Spec.lean:141`; minimal reproducer `individual q : BitVec 4` + one action + `sat trace [t] { bump }`; `Veil/Frontend/DSL/Tactic.lean:328,473,486,551,1307,1334` |
| 18 | An `invariant` that **mentions** a `BitVec`-valued state field, in a module carrying `#check_invariants` | **Blocks every inductiveness VC** with `incorrect number of universe levels instPowNat`; the initialization VC and every `doesNotThrow` VC still pass. On `Minip` all six actions fail identically — including `finalize`, whose body is `pure ()`, which places the defect in VC *construction* rather than in any action body. This is a **second, independent** upstream `BitVec` defect alongside #17: #17 blocks `sat`/`unsat trace` through `veil_bmc`'s `veil_destruct`, this one blocks `#check_invariants`, and neither is fixed by the other's candidate fix. Consequence: `queue_tags` cannot be machine-checked, so it is **hand-checked inductive** (see the prose entry). Corrects #17's "`#check_invariants` looked unaffected", which was measured under `lean env lean` and is superseded. | `lean_run_code` probes `ProbeBoolOnly` / `ProbeBoolBv` / `ProbeA` / `ProbeB` (minimization below); `#check_invariants` on `Panther/Protocols/Minip/Spec.lean` (6/6 inductiveness VCs 💥, init ✅) |
| 19 | An action whose enabledness mentions a **theory immutable** — `require src = client_ep` (`ping_packet_event`), `require end_ ≤ request_len` (`client_send_event`) | **Supported since ruling R32 (2026-08-25); `#gen_tester` REJECTED the action before it.** The enabledness formula names the immutable as `th.<f>`, and `elabGenTester` used to build its `tracked` set from ``mod.signature.filterMap (find (Name.append `st sc.name))`` — only `st.`-prefixed *mutables* ever entered it — so ``checkCommand``'s `.declare` arm threw: ``#gen_tester: template for `ping_packet_event` declares `th.client_ep`, which is neither a state field nor a parameter of the action``, and the same for ``client_send_event`` / ``th.request_len``. R32 rules a theory immutable a legitimate template symbol: `ActionTemplate.theorySyms` carries `(SMT symbol, field, sort)` for every immutable of the module on the same all-fields terms as `stateSyms` (R24), `NctModule.readTheoryField` reads one back off the `Theory` instance, and `elabGenTester` tracks `th.<f>` exactly as it tracks `st.<f>`. The **binding cadence differs and that is the whole content of the ruling**: the theory is constant for a run, so a session binds it once at startup, where the state is re-bound whenever the runtime moves on. Non-scalar theory fields are still rejected, by a guard mirroring R26's: ``theory field `f : T` is neither `Bool` nor `BitVec k`; the SMT-visible theory must be scalar (AR-7)``. All four minip exported actions now carry a template. | `Panther/Nct/Types.lean` (`theorySyms`, `readTheoryField`); `Panther/Nct/Elab/GenTester.lean` `templateFor` (the scalar guard), `elabGenTester` (`thFields`, `tracked`, `readTheoryAlts`); `Panther/Protocols/Minip/Spec.lean` (`#gen_tester` over all four actions); `PantherTest/MinipTemplates.lean` (`bindTheory`, the packet and send sampling guards) |
| 20 | Ivy's `now_millis_last_bp`, a host-computed elapsed time, ported as `current_time := now_ms - last_bp_ms` | **Supported, but the subtraction is `BitVec 64` arithmetic and therefore wraps.** Ivy's timer is monotonic by construction; the Veil port takes `now_ms` as a parameter, so nothing in the spec forces it to be. If the runtime ever feeds a `now_ms` below `last_bp_ms` — a wall-clock regression, an NTP step, or a per-connection clock — `current_time` becomes a value near `2^64`, and `frame_pong_handle`'s `require current_time < 3000` reads that as a spec violation the IUT did not commit. **Runtime obligation (T5.2/T5.3): `now_ms` must be a monotonic count of milliseconds since tester start, never a wall-clock read.** | `Panther/Protocols/Minip/Spec.lean` `frame_ping_handle`, `frame_pong_handle`; `BitVec.sub` is wrapping (`Fin` subtraction mod `2^64`) |
| 21 | Ivy's `after init` — the state the generated tester starts every run from (`ping_application.ivy:12-14`, `ivy_ping_client_behavior.ivy:43-49`) | **Needs an extraction `#gen_spec` does not perform.** After `#gen_spec` the environment holds `M.initializer`, `M.initializer.ext` and `M.Init`, but no `M.initializer.ext.extracted`: nothing runnable computes the post-`after_init` state, and the only executable value of the state type is `default`, which zeroes every field. That default is **not** the initial state — minip's `after_init` ends `ping_data := ping_word`, so a runtime seeded from `default` would quietly test the `ping_data = 0` case (the reason `PantherTest/MinipTemplates.lean` writes `initState` out by hand rather than taking `default`). `#gen_tester` therefore calls `Veil.Extract.specializeAndExtractInitializer` itself and emits `NctModule.init : ρ → Option σ` = ``extractValidStates (M.initializer.ext.extracted Theory State) th default |>.findSome? id``. Measured on minip: the outcome list is a **singleton success**, and running it from a deliberately junk pre-state (every field the opposite of `initState`'s) still reproduces `initState` field for field — `after_init` assigns all fourteen, so the `default` seed is inert. Consequence recorded below: inserting this extraction ahead of the template loop permuted the `declare-const` order of two pinned templates, which were re-pinned, not weakened. | `Panther/Nct/Types.lean:51` (`init`); `Panther/Nct/Elab/GenTester.lean:250` (`extractedInitializerName`), `:260` (`extractInitializer`), `:287` (the call), `:387` (the emission); `Veil/Frontend/DSL/Action/Extract.lean:247` (`specializeAndExtractInitializer`), `:394` (`extractValidStates`); `PantherTest/Init.lean` (`#guard_msgs`, both modules); `PantherTest/MinipTemplates.lean:223`, `:261` (the re-pinned order) |

## Two independent constraints

Action-parameter types are governed by two constraints that are easy to conflate. They are not the
same axis and they do not have the same remedy.

1. **Spelling** — can the deriving handler render the parameter's type back to syntax?
   This is a property of *how the type is written*, not of its size. It was a hard blocker for every
   inline `BitVec k`; it is now fixed (R13).
2. **Cardinality** — how big is the resulting `Label`?
   This is a property of *how large the type is*, and no spelling changes it. It does not make a
   type illegal; it decides which of Veil's tools can run on the module.

## Entry #0 — `Nat` action parameter (spelling axis: rejected, permanently)

`#gen_spec` fails with three errors, all at the `#gen_spec` command:

```
error: failed to synthesize instance of type class
  Enumeration ℕ
error: failed to synthesize instance of type class
  FinEncodableInjOnly ℕ        (reported twice)
```

Each carries a `Hint: Adding the command `deriving instance Veil.Enumeration for Nat` …`. The hint
is a dead end for `Nat`: the derived instances enumerate the type, and `Nat` is infinite. AR-8 is
confirmed — an unbounded numeric action parameter cannot be ported directly. Hence the port
convention: BitVec/Bool/enum parameters only — never `Nat`, `UInt8`, `Option`, or a structure.

## Entry #0b — `BitVec 64` action parameter

### Spelling: was broken for every width, now fixed in the fork (decision R13, 2026-08-21)

Originally `#gen_spec` failed with a single error:

```
error: typeExprToSyntax: unsupported expression kind 64
```

Root cause: the `FinEncodableInjOnly` deriving handler converts each label field's type `Expr` back
to `Syntax` with `typeExprToSyntax`, which handled `.const`/`.app`/`.fvar`/`.mdata`/`.sort` but not
`.lit` — and the `64` in `BitVec 64` is a raw `Nat` literal, reached by recursing through the
`.app`. The failure happened strictly *before* any instance was looked up, which is why supplying
`Veil.FinEncodable (BitVec n)` did not change it. Measured: `BitVec 32` failed identically
(`unsupported expression kind 32`), so **width was never the variable** — D17's pre-planned
fallback of narrowing `now_ms` to `BitVec 32` would not have helped.

Plan decision **D17 stands**: every exported action keeps `(generating : Bool) (now_ms : BitVec 64)`
as leading parameters, written inline. The gap is closed at the root, in the fork, by a two-line
addition to the deriving handler (`Veil/Frontend/DSL/State/Types.lean`, commit `4d7d90f`) — the only
edit this spike makes under `Veil/`, kept minimal so it stays upstream-mergeable:

```lean
  | .sort .. => `(Type _)
  -- A numeric argument such as the width in `BitVec 64` is a raw literal, not a `const`.
  | .lit (.natVal n) => `($(Syntax.mkNumLit (toString n)))
  | _ => throwError "typeExprToSyntax: unsupported expression kind {e}"
```

With it, `ProbeBv64`'s `#gen_spec` elaborates. This is a genuine upstream bug and worth reporting to
Veil. It also makes the type-abbreviation trick (`abbrev Bv64 := BitVec 64`, which sidestepped the
handler by keeping the field type a `.const`) unnecessary — an `abbrev` was only ever a workaround
for the spelling axis and never affected cardinality.

Elaborating `ProbeBv64` needs `Veil.FinEncodable (BitVec n)`: Veil ships the
`Veil.Enumeration (BitVec n)` instance (`Veil/Frontend/Std.lean`) but no `FinEncodable` counterpart.
That instance is `Panther/Nct/Instances.lean`, imported from `Panther.lean` and from the probe.
Measured post-patch by commenting the import out and rebuilding: `#gen_spec` then fails with
`failed to synthesize instance of type class FinEncodableInjOnly (BitVec 64)` (×2) and the pinned
`#eval` degrades to a `sorry`-dependent abort. The instance is load-bearing, not decoration.

### Cardinality: `2 ^ 64`, which scopes out the *concrete* model checker only

Every `veil module` unconditionally derives `Veil.Enumeration` and `Veil.FinEncodableInjOnly` for
its `Label` (`Veil/Frontend/DSL/Module/Util/Assemble.lean:156`), and the derived `card` is the
product of the cards of all action-parameter types. Pinned measurement:

```lean
/-- info: 18446744073709551616 -/
#guard_msgs in
#eval Veil.FinEncodableInjOnly.card (κ := ProbeBv64.Label)
```

That number is materialised **only by the concrete (explicit-state) model checker**, which selects
an `ActionStatUpdate` instance on the module's `Label` and allocates the label space eagerly:
`empty := Array.replicate instf.card default`
(`Veil/Core/Tools/ModelChecker/Concrete/Core.lean:105`) and
`empty := Vector.replicate instf.card default` (`:118`). At `card = 2 ^ 64` that is an immediate
out-of-memory, not a slow path, and `dump` additionally walks `Enumeration.allValues`, a `List` of
the same length. There is no HashMap fallback to escape to: that instance (`Core.lean:129`,
`priority := low`) only applies to a `κ` *without* `FinEncodableInjOnly`, and `Label` always has one.

Consequence, recorded as the spike's scope decision:

- **Out of scope** for any module with a wide (`BitVec 32`/`BitVec 64`) action parameter: concrete
  `#model_check` and anything else that enumerates `Label`.
- **In scope and unaffected**: `#gen_spec`, symbolic `sat trace`, SMT verification, and the
  executable `NextAct.extracted` path. None of them materialise the label space. (This is a claim
  about *cardinality only*. `sat trace` turns out to be blocked on a `BitVec`-valued **state field**
  for an unrelated reason — see entry #17 — which is a different axis again and not a counterexample
  to anything here.)

Cardinality does **not** narrow the type convention. Parameters stay `BitVec k`, `Bool`, or Veil
enums; what changes is which tool you point at a module that uses a wide one.

> **Warning, same axis.** `abbrev BitVecAsFinset (α) [FinEncodable α] := BitVec (FinEncodable.card α)`
> (`Veil/Frontend/DSL/State/Concrete.lean:236`) now type-checks at `α := BitVec 64`, yielding a
> `BitVec (2 ^ 64)` — a side effect of the new `FinEncodable (BitVec n)` instance. It is opt-in via
> the concrete-representation registry (`ConcreteRegistry.lean:99`); the defaults are `ExtTreeSet`
> for relations and `ExtTreeMap` for functions, so nothing selects it implicitly. Do not request the
> `BitVecAsFinset` representation for a field indexed by a wide bitvector.

## Entry #0c — the width spelling, on any action with two or more parameters

Entry #0b's conclusion — "inline `BitVec k` action parameters work" — was measured on
`ProbeNat`/`ProbeBv64`, whose actions take exactly one parameter. That is the one shape in which the
remaining half of the bug is invisible. Writing the first module to the D17 convention exposed it:

```
error: Application type mismatch: The argument
  ℕ
has type
  Type
of sort `Type 1` but is expected to have type
  ℕ
of sort `Type` in the application
  @OfNat.ofNat ?m.107 ℕ
```

six times, all reported at `#gen_spec`.

The width of a source-level `BitVec 64` is **not** a raw literal. Dumping the `Label` field type of
a module that does elaborate (`action step (v : BitVec 4)`) gives:

```lean
Expr.app (Expr.const `BitVec [])
  (Expr.app (Expr.app (Expr.app (Expr.const `OfNat.ofNat [Level.zero]) (Expr.const `Nat []))
    (Expr.lit (Literal.natVal 4)))
    (Expr.app (Expr.const `instOfNatNat []) (Expr.lit (Literal.natVal 4))))
```

`typeExprToSyntax` (`Veil/Frontend/DSL/State/Types.lean:768`) walks that `.app` spine and rebuilds it
as an application *without* `@`, so `ℕ` — the implicit type argument — is handed to `OfNat.ofNat`'s
first **explicit** parameter, the raw literal `n`. The standalone repro needs no Veil module at all:

```lean
open Veil in
#check (FinEncodableInjOnly.card (κ := BitVec (OfNat.ofNat ℕ 4 (instOfNatNat 4))))
-- error: … in the application @OfNat.ofNat ?m.1 ℕ
```

The T0.3 patch (`| .lit (.natVal n) => …`) removed the `throwError` raised by the *nested* literal
inside that `OfNat` application, but the syntax it then produces is ill-formed. The mismatch stays
latent because the rendered field-type syntax is only *elaborated* when it appears inside
`FinEncodableInjOnly.card (κ := τ)`, which `mkLocalEncodeSyntax` (`:804`) emits for a constructor's
second and later fields and `mkCtorCardSyntax` (`:792`) emits for a constructor's offset — neither of
which fires for a `Label` with one single-field constructor. Measured, all with
`import Panther.Nct.Instances` present:

| module shape | `#gen_spec` |
|---|---|
| one action, `(v : BitVec 4)` | ok |
| one action, `(now_ms : BitVec 64)` | ok |
| one action, `(b : Bool)` | ok |
| one action, `(b : Bool) (v : BitVec 4)` | **error** |
| one action, `(v : BitVec 4) (w : BitVec 4)` | **error** |
| one action, `(generating : Bool) (now_ms : BitVec 64)` | **error** |
| **two** actions, `(v : BitVec 4)` and `(w : BitVec 4)` — one field each | **error** |

The last row is the discriminating one: two single-field constructors also fail, so the trigger is
"≥2 fields **or** ≥2 constructors", not the field count alone. `mkLocalEncodeSyntax`'s single-field
case is `(FinEncodableInjOnly.encode ($f)).val`, which uses no type syntax at all; the second
constructor is what forces `mkCtorCardSyntax` to embed the *first* constructor's field type as an
offset.

D17 puts `(generating : Bool) (now_ms : BitVec 64)` in front of every exported action, so every
conventional action has at least two `Label` fields and every one of them would hit this.

### Resolution (ruling R20, 2026-08-21, commit `977a658`): fix the handler, keep the width plain

The interim spelling `BitVec (nat_lit k)` worked — `nat_lit` forces an `Expr.lit (.natVal k)`,
exactly the shape T0.3 renders — but it is a workaround for a bug whose other half was still in the
fork's own tree. R20 closes it at the root, extending the T0.3 patch by one guard placed ahead of
the `match`:

```lean
  -- A source-level numeral such as the width in `BitVec 64` elaborates to
  -- `@OfNat.ofNat ℕ 64 (instOfNatNat 64)`; the `.app` arm below would re-render that spine
  -- without `@`, putting `ℕ` in `ofNat`'s explicit literal slot. Emit the numeral instead.
  if let some n := e.nat? then return (← `($(Syntax.mkNumLit (toString n))))
```

`Lean.Expr.nat?` (`Lean/Expr.lean:1771`) matches exactly `OfNat.ofNat _ (.lit (.natVal n)) _`, so it
is disjoint from the existing `.lit (.natVal n)` arm — a raw literal is not in `nat?`-normal form —
and the `.lit` arm is kept for widths that reach the handler already reduced. The guard intercepts
only expression shapes that rendered ill-formed syntax before, so it has no regression surface;
`lake build VeilTest` is green with it.

**Convention: write action-parameter widths plainly, `BitVec 64` / `BitVec 4`.** `nat_lit` is
withdrawn from `PantherTest/Toy.lean`, and `PantherTest/ProbeNatEnumeration.lean`'s third module
`ProbeBvArity` pins the fix in the build: two actions (≥2 constructors), one of them with three
fields (≥2 fields), plain widths, `#gen_spec` unguarded. `abbrev Bv64 := BitVec 64` stays rejected —
it contradicts D17 and #0b, and is now unnecessary. **Both halves of this fix are worth reporting
upstream together: they are one bug.**

## Entry #1 — cvc5 session API facts

What `Panther/Nct/Smt/Session.lean` (T1.2) had to know about lean-cvc5 at the pin (`ef0efbf`,
cvc5 1.3.2) that was not obvious from the outside. All line numbers are in
`.lake/packages/cvc5/cvc5.lean` unless stated otherwise. Most facts below are quoted from a
signature or were established by executing the session; the one exception is the `#b0101`
bit-vector padding width claim, which the controller's reviewer confirmed by hand with the cvc5
CLI during fix round 1 (2026-08-21) and which is now pinned mechanically by
`PantherTest/Session.lean`'s `sat 4 5` guard (the width `4` alongside the value `5`).

### `InputParser.isDone` is the wrong loop condition

The natural incremental parse loop, `while !(← parser.isDone) do cmd ← nextCommand; cmd.invoke …`,
is **wrong**: with `setIncrementalStringInput`, `isDone` stays `false` after the last appended
command has been consumed, and only flips to `true` once `nextCommand` has actually returned a
*null* command. `cvc5Test/Unit/ApiInputParser.lean:87-107`
(`setAndAppendIncrementalStringInputInterleave`) pins exactly this: after invoking all three
appended commands it asserts `assertFalse (← parser.isDone)`, then reads one more command,
`assertTrue cmd.isNull`, and only then `assertTrue (← parser.isDone)`. An `isDone`-driven loop
therefore runs one extra iteration and invokes a null `Command`.

Both canonical loops in the tree instead terminate on the null command:

- `ApiInputParser.lean:56-62` uses the `nextCommand?` helper (`cvc5.lean:2620`, returns `none` when
  `cmd.isNull`) and stops on `none`;
- lean-smt's `runQuery` (`.lake/packages/smt/Smt/Reconstruct.lean:271-278`) uses
  `while true do let cmd ← parser.nextCommand; if cmd.isNull then break; _ ← cmd.invoke solver sm`.

`parseAll` follows the first form. It needs no `partial`: `repeat … | none => break` suffices.

### Signatures that forced an adaptation

| Symbol | Signature at the pin | Consequence |
|---|---|---|
| `InputParser.new` (`:579`) | `(solver : Solver) → (sm : Option SymbolManager := none) → Env InputParser` | the symbol manager must be wrapped: `InputParser.new solver (some sm)` |
| `InputParser.setIncrementalStringInput` (`:2602`) | `InputParser → (lang : InputLanguage := .SMT_LIB_2_6) → (name : String := "lean-cvc5") → Env Unit` | both trailing arguments are defaulted; passed `(name := "panther-nct")` so parse errors name the source, mirroring the cvc5 unit tests' `(name := "input_parser_black")` |
| `TermManager.mkBitVector` (`:2191`) | `TermManager → (size : UInt32) → (val : UInt64 := 0) → Env Term` | **no adaptation needed** — `mkBitVector w.toUInt32 n.toUInt64` already matches; the only defaulted argument *is* `val` |
| `Command.invoke` (`:2540`) | `Command → Solver → SymbolManager → Env String` | returns the command's output string; cvc5 reports invoke-time failures (e.g. a duplicate `declare-const`) as a `(error ...)` string on this output rather than by throwing, so `parseAll` (fix round 1) checks it with `out.startsWith "(error"` instead of discarding it |
| `Env.runIO` (`:2476`) | `Env α → IO α` | the whole `IO`-facing surface of `Session` is `Env.runIO` over an `Env` action |

### Accepted option names

All five names the session sets are accepted by `Solver.setOption` (`:2644`) on cvc5 1.3.2 — no
error is raised while building the session, which the passing `#guard_msgs` transitively proves
(`setOption` errors surface as `IO` errors out of `Session.create`):

`incremental`, `produce-models`, `produce-unsat-assumptions`, `seed`, `sat-random-seed`.

`seed` is cvc5's global RNG seed and `sat-random-seed` the seed of the SAT backend; both are set
from the one `seed : Nat` argument so a sampling run is reproducible from that number alone.
`Solver.getOptionNames` (`:2850`) was therefore never needed.

### The value-decoding path that works

For bit-vector values the path is entirely structured; the printed-term fallback is never reached:

1. `Solver.getValue` (`:2981`, `Env Term`) after a `sat` `checkSatAssuming`;
2. `Term.isBitVectorValue` (`:1652`) — a **pure** `Bool`, not an `Env` action;
3. `Term.getBitVectorValue : Term → UInt32 → Except Error String` (`:1660`) — also pure, in
   `Except`, not `Env`. Called with base `2`, it returns the bits **without** a `#b` prefix, so the
   string's length is exactly the declared width: `x : (_ BitVec 4)` with `x = 5` yields `"0101"`,
   decoding to `Value.bv 4 5`. Booleans go through `Term.getBooleanValue` (`:1649`), same shape.

`decodePrinted` (`#b…`/`#x…`/`true`/`false`/`(_ bvN W)`) is retained only as the fallback for terms
that are neither bit-vector nor boolean values.

### Lean v4.28 string API, not a cvc5 fact but adjacent

`decodePrinted` had to be adjusted for the toolchain, not for cvc5: `String.drop` now returns a
`String.Slice`, which has no `splitOn` and whose `length` is deprecated. Convert with
`String.Slice.copy` (`Init/Data/String/Basic.lean:816`). `String.dropRight` is deprecated in favour
of `String.dropEnd`, which returns a `String.Slice` carrying `toNat?`.

### R18 — enum values are out of the SMT-visible surface (2026-08-21)

Controller ruling on fix round 1: Veil enums never reach the SMT bridge in this spike. The minip
port encodes tags as `BitVec 8`, so no enum-typed action parameter will exist for
`Session.mkValue`/`Session.value` to round-trip. `ArgSort.enum`/`Value.enum` stay in `Types.lean`
(the plan's §C.3 names are frozen), but `Session.mkValue (.enum _)` now throws instead of minting
an `Integer` term that nothing downstream expects. Task T2.1's `#gen_tester` will reject
enum-typed action parameters outright rather than emit a template that hits this throw at runtime.

## Entry #2 — toy sampler latency

First wall-clock number for the ported generator loop, measured by the unguarded `#eval` at the end
of `PantherTest/Sampler.lean` and read from the build log:

```
info: PantherTest/Sampler.lean:47:0: latency 64ms / 1000 samples = 0.064000 ms/sample; relaxations 302
```

1000 `Sampler.sample` calls, one parameter (`step_v : BitVec 4`), one session reused across all
1000 (each call is a `push`/`pop` pair), seed 42, `uname -m` = `arm64` (Apple Silicon, Darwin
25.6.0). **0.064 ms/sample.**

The relaxation count is the useful second number: 302 of the 1000 draws proposed a value outside
`step`'s `require` and needed exactly one unsat-core retraction before the solver committed. The
legal set has 11 of 16 inhabitants, so 5/16 = 31.25% of uniform proposals are expected to be
illegal; 30.2% observed. It is also the positive evidence that the core filter actually removes a
member — a filter that matched nothing would leave `assumptions` unchanged and spin the `repeat`
loop forever rather than fail.

Caveat on what this number does and does not cover: a single unconstrained 4-bit parameter over a
5-line template is the cheapest possible query. It bounds the per-call overhead of the Lean/cvc5
boundary (term construction, `checkSatAssuming`, `getValue`, `push`/`pop`), not the solve time of a
real protocol template.

## Entry #5 — per-session query statistics and an optional per-query time limit (R21)

Ivy's `gen::solve` keeps no accounting at all, and its loop condition is `if (res != z3::unsat)
break;` — so an `unknown` answer falls through to `get_model()` and counts as a *successful* sample.
This port deliberately diverges (plan §4.3): `Sampler.sample` returns `none` on `unknown`. That
makes a solver which gave up indistinguishable, at the call site, from an action that is genuinely
disabled. R21 closes the observability half of that divergence without changing the behaviour.

`Session` now carries an `IO.Ref SessionStats`. `Session.checkSatAssuming` brackets the call with
`IO.monoMsNow` and tallies `queries`, `sat`, `unsat`, `unknown`, `totalQueryMs` and `maxQueryMs`;
`Session.getStats` reads them back. The rule the counters encode: **`unknown` is counted, never
silently retried** — nothing in the sampler re-asks a query the solver could not answer, so a
non-zero `unknown` is always visible in the statistics rather than buried in a retry loop.

The guard in `PantherTest/Sampler.lean` asserts *relations*, not counts, so it is stable across
seeds: `queries == sat + unsat + unknown` (nothing is dropped from the tally), `unknown == 0` (the
toy template never defeats the solver), and `unsat` equal to the relaxations the samples reported
(every unsat answer costs exactly one unsat-core retraction).

### Option name for the per-query limit

`Session.create` takes a trailing `queryTimeoutMs : Nat := 0`; when non-zero it sets **`tlimit-per`**
— cvc5 1.3.2's per-query limit, in milliseconds. Probed directly on 1.3.2 through
`Solver.setOption`:

| option | result |
|---|---|
| `panther-not-an-option` | rejected — `cvc5.Error.error "unrecognized option: panther-not-an-option."` |
| `tlimit-per` | accepted |
| `tlimit` | accepted, but it is the whole-run limit, not the per-query one |

The rejected name is the control: `setOption` really does refuse names it does not know, and the
refusal is a catchable error out of `Env.runIO`, so "accepted" is evidence rather than silence. That
control retroactively also backs entry #1's claim about the five default option names.
`Session.create tm template 42 250` was then exercised end to end: the session builds, a sample
succeeds, and `getStats` reports `queries 1; unknown 0; maxMs 1`.

## Entry #6 — `#gen_tester`: the M2 template route

`#gen_tester [act₁, …]` defines `M.<act>.template : Panther.Nct.ActionTemplate` per listed action
and `M.nctModule : Panther.Nct.NctModule M.Theory (M.State M.FieldConcreteType) M.Label`. Every
template is produced by Veil's own SMT discharge pipeline stopped just before the solver call; no
term translator of our own exists. All line numbers are at the upstream pin.

### Internals used

- `Veil.getCurrentModule` (`Veil/Frontend/DSL/Infra/EnvExtensions.lean:70`) — throws after
  `end M`, and nothing writes `GlobalEnvironment.modules`, so `#gen_tester` **must sit inside the
  module block, after `#gen_spec`**. `#extract!` (`Extract.lean:278`) needs the open module too.
- `Module.throwIfSpecNotFinalized` / `uninterpretedParamIdents` / `actions` / `theoryStx`
  (`Veil/Frontend/DSL/Module/Util/Basic.lean:171`, `:271`, `:401`, `:501`);
  `ProcedureSpecification.params` (`Module/Representation.lean:278`) — exactly the action's own
  binders, `generating`, `now_ms`, … in order; `Module.signature` for the state fields.
- `toExtName` / `toWpName` / `toExtractedName` (`Veil/Frontend/DSL/Util.lean:23`, `:28`, `:24`);
  `stateIdent`, `theoryIdent`, `labelTypeName`, `fieldAbstractDispatcher`,
  `fieldConcreteDispatcher`, `fieldLabelToDomain`/`ToCodomain`, `assembledNextActName`
  (`Veil/Frontend/DSL/Module/Names.lean`).
- `elabVeilBmc` (`Veil/Frontend/DSL/Tactic.lean:1328`) — the mirrored sequence; `veil_destruct`
  syntax `:140` and `elabVeilDestructAllHyps` `:458` — the `only [...]` idents are compared raw
  against the hypothesis type's head constant, hence `resolveGlobalConstNoOverload` on `State` and
  `Theory` first; `elabVeilIntros` `:1157` is `unhygienic intros`, which is why binder names survive;
  `mkVeilSmtTactic` `:872-882` — hints are `getPropsInContext` (`:333`), and `embedBool := !trust`.
- `Veil.Extract.specializeAndExtractSingle` (`Veil/Frontend/DSL/Action/Extract.lean:231`), run per
  action in internal mode; `Veil.Extract.extractAllOutcomes` (`:398`) runs the result. See
  "`exec` — internal-mode extraction" below; `runGenExtractCommand` (`:299`) is *not* called.
- `Veil.extractAssertionSources` (`Veil/Frontend/DSL/Module/AssertionInfo.lean:20`) with
  `(← getFileMap)`, as `Module/Elaborators.lean:921` calls it; `AssertionId = ℤ`.
- lean-smt, fork `v4.28.0-for-veil-experimental`: the model is `Smt.smt`
  (`Smt/Tactic/Smt.lean:165-200`); `genUniqueFVarNames` `:146`; `prepareSmtQuery` `:155`;
  `Smt.Preprocess.{Result, getPropHyps, applySteps}` (`Smt/Preprocess/Basic.lean:15`, `:21`, `:40`);
  the steps `pushHintsToCtx`, `intros`, `negateGoal`, `normalize`, `embeddingWithConfig`
  (`PushHintsToCtx.lean:15`, `Intros.lean:29`, `NegateGoal.lean:16`, `Normalize.lean:16`,
  `Embedding.lean:44`); `Query.generateQuery` (`Smt/Translate/Query.lean:250`; `addCommandFor`
  `:146`, `addDeclareCommandFor` `:135` — the `declare-sort` fallback); `Command` and
  `cmdsAsQuery` (`Smt/Translate/Commands.lean:17`, `:76`); sort spellings copied from
  `Smt/Translate/BitVec.lean:38` (`(_ BitVec k)`) and `Smt/Translate/Bool.lean:18` (`Bool`).

### The goal and the exact tactic sequence

Per action, with relative identifiers (the command runs in the module's namespace):

```
∀ (th : @Theory) (st : State FieldAbstractType)
  (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4),
  ¬ ¬ step.ext.wp @Theory (State FieldAbstractType) FieldAbstractType generating now_ms v
        (fun _ => True) (fun _ _ _ => False) th st
```

`step.ext.wp : (ρ σ : Type) → (χ : State.Label → Type) → [χ_rep] → [χ_rep_lawful] →
[IsSubStateOf (State χ) σ] → [IsSubReaderOf Theory ρ] → Bool → BitVec 64 → BitVec 4 →
(ℤ → Prop) → (Unit → ρ → σ → Prop) → ρ → σ → Prop`, with body
`v > 3 → ¬v = 7 → post () r (setIn …)`: an external `require` is an assumption on the caller, so
`wp ⊤ ⊥` is "disabled" and `¬ wp ⊤ ⊥` the enabledness. The outer `¬` is `sat trace`'s (see
Polarity). The goal ranges over `FieldAbstractType` like every Veil SMT goal; `exec` uses
`FieldConcreteType`.

```
veil_simp only [nextSimp, step.ext.wp];
veil_simp only [↓ Veil.existsQuantifierSimpGuarded];
veil_intros;
veil_destruct only [Toy.Theory, Toy.State];
try dsimp [Inhabited.default, FieldAbstractType, State.Label.toDomain, State.Label.toCodomain];
veil_simp only [smtSimp];
try dsimp [Inhabited.default, FieldAbstractType, State.Label.toDomain, State.Label.toCodomain]
```

Goal after the prefix — `step`:
`generating : Bool, now_ms : BitVec 64, v : BitVec 4, st.x : Bool ⊢ ¬(v > 3#4 ∧ ¬v = 7#4 ∧ ¬False)`;
`noop`: the same context, `⊢ False`; a probe action `guard` with `require generating ∧ x ∧ k ≠ 0`
(`k : BitVec 8`): `⊢ ¬(generating = true ∧ st.x = true ∧ ¬k = 0#8 ∧ ¬False)`.

Then, as `veil_smt` would: `applySteps g (getPropHyps) #[pushHintsToCtx, intros, negateGoal,
normalize, embeddingWithConfig { embedBool := false }]`, `genUniqueFVarNames`,
`prepareSmtQuery`; `setLogic "ALL" :: ⟨declarations lean-smt left out⟩ ++ cmds`; `cmdsAsQuery`.

### Three measured departures from a verbatim `elabVeilBmc`

1. **`veil_destruct only [Theory, State]`.** Unrestricted, `veil_destruct` also destructs the
   `BitVec` parameters: `v : BitVec 4` becomes `v.toFin.val : ℕ` and `v.toFin.isLt`, the goal
   `{ toFin := ⟨v.toFin.val, _⟩ } > 3#4 ∧ …` — a template over ℕ, and no `v` to pin.
2. **The action's `ext.wp` in the first simp set.** `nextSimp` unfolds `step.ext.wp` only by
   accident — `¬(c → post)` matches a negated-implication lemma through the `@[reducible]`
   definition — and leaves `noop.ext.wp` folded, after which lean-smt fails on
   `fun __veil_f => instFieldRepresentationIndividual Bool` ("SMT-LIB does not support lambdas").
3. **No `mkInferNonemptyIfUntrustedTactic`** (private; only uninterpreted sorts need it, and the
   command refuses modules that have any).

### Polarity — why `¬ ¬ wp`, not the brief's `¬ wp`

With `∀ …, ¬ wp ⊤ ⊥` the prefix leaves `⊢ v > 3#4 ∧ ¬v = 7#4 ∧ ¬False`: the enabledness as the
*goal*. lean-smt proves by refutation (`negateGoal`), so its query would assert `¬ enabled` —
samples of the disabled region. Worse, once `noop.ext.wp` unfolds its enabledness is `True` and
`veil_simp` *closes* the goal, discarding the local context that is the symbol table. `sat trace`'s
shape `∀ …, ¬ (formula to sample)` fixes both: the goal is `¬ enabled` (`False` for `noop`, never
closed) and the query asserts `enabled`. A closed goal now means "never enabled" and is an error.
The price is cosmetic: lean-smt's `smt_normalize` set does not strip `¬¬`, so `step`'s assertion
reads `(not (not (and …)))`. The solver does not care; T2.2 compares value sets.

### Symbol-naming convention observed

- Parameters keep their binder names (`generating`, `now_ms`, `v`): `veil_intros` is
  `unhygienic intros`, and the goal's binders are built with `mkIdent p.name`, not hygienic
  quotation names (`th`/`st` likewise, else the fields would be `st✝.x`).
- State fields are `st.<field>` (`elabVeilDestructSpecificHyp`: `Name.append name fieldName`), a
  legal simple SMT symbol after `genUniqueFVarNames` (`quoteSymbol` leaves `.` unquoted).
- lean-smt's `normalize` reverts every hint together with the locals it depends on and re-introduces
  each `Bool` local as a `Prop` under a fresh binder name (`generating` ↦ `x✝`, `st.x` ↦ `x`).
  `embedBool := false` does not change this — it is `normalize`, not `embedding`. `Result.map`
  (new local ↦ old locals) recovers the origin; `LocalContext.setUserName` restores the names
  before `genUniqueFVarNames`, and the sort is read from the *original* local (lean-smt declares the
  `Prop` re-binding as `Bool`, which is what `ArgSort.bool` expects).
- lean-smt declares only symbols reachable from the hints. `noop` mentions nothing; `step` never
  mentions `generating`, `now_ms`, `st.x`. Missing state fields, `generating`, `now_ms` and
  parameters are prepended as `declare-const`, in that order, with the two sort spellings above.

### Generated templates (toy module, verbatim)

`step`:
```
(set-logic ALL)
(declare-const st.x Bool)
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
(declare-const v (_ BitVec 4))
(assert (not (not (and (bvugt v #b0011) (and (not (= v #b0111)) (not false))))))
```
`paramSyms = #[{ name := "v", sort := bv 4 }]`, `stateSyms = #[("st.x", "x", bool)]`,
`generatingSym = "generating"`, `nowSym = "now_ms"`.

`noop`:
```
(set-logic ALL)
(declare-const st.x Bool)
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
```
`paramSyms = #[]`, same `stateSyms`/`generatingSym`/`nowSym`.

`guard` (probe only, not in `PantherTest/Toy.lean`):
```
(set-logic ALL)
(declare-const now_ms (_ BitVec 64))
(declare-const k (_ BitVec 8))
(declare-const st.x Bool)
(declare-const generating Bool)
(assert (not (not (and generating (and st.x (and (not (= k #b00000000)) (not false)))))))
```

### `exec` — internal-mode extraction (ruling R27)

`nctModule.exec` does not go through `NextAct.extracted`. Veil assembles that from the `act.ext`
(external-mode) actions, and in external mode `VeilM.require` *is* `assume`
(`Veil/Frontend/DSL/Action/Semantics/WP.lean:31-34`): a violated `require` prunes the execution, so
`exec` returned `[]` — indistinguishable from "the action was disabled", and naming no assertion.
The oracle (T3.1, plan §4.1) needs the opposite: a failed `require` on a *replayed* label is the
IUT's violation and must carry an assertion id; on a *sampled* label it is a sampler bug.

`#gen_tester` therefore extracts every action of the module a second time, in **internal** mode —
`Veil.Extract.specializeAndExtractSingle … (intoMonadicActions := true) mod act.info`
(`Extract.lean:231`), the call shape `specializeAndExtractInternalMode` (`:250-255`) uses for
procedures — producing `M.<act>.extracted : (ρ σ : Type) →
[IsSubStateOf (State FieldConcreteType) σ] → [IsSubReaderOf Theory ρ] → <params> →
VeilMultiExecM Std.Format ℤ ρ σ Unit`. In internal mode `require` extracts as `VeilExecM.assert`
(`ConstrainedExtractResult.require_VeilM`, `:339-344`), and the `ExId` it throws is what
`getExecutionOutcome` (`:377-381`) turns into `Veil.ExecutionOutcome.assertionFailure e st`. `exec`
is then a `match` over *all* `Label` constructors, each arm applying that action's extraction to the
label's arguments under `extractAllOutcomes` — all actions, not only those listed in
`#gen_tester [ … ]`, because the runtime replays labels of unlisted actions too.

Measured on the toy module with `#gen_tester [step]`, so `noop` is deliberately unlisted:

| call | before (`a188d99`) | after R27 |
|---|---|---|
| `exec (Label.step true 0 2)`, violating `require v > 3 ∧ v ≠ 7` | `[]` | `[assertionFailure 0 { x := false }]`, and `assertionInfo 0 = some "step:12:2"` — the `require`'s own line |
| `exec (Label.step true 0 5)` | `[success { x := true }]` | `[success { x := true }]` |
| `exec (Label.noop true 0)` | `[success { x := false }]` | `[success { x := false }]` |

Four consequences worth knowing:

- **`ensure` inverts.** `VeilM.ensure` is `assert` externally and `assume` internally
  (`WP.lean:36-39`), the exact mirror of `require`. Under internal-mode extraction a violated
  `ensure` therefore *prunes* instead of raising `assertionFailure`. Neither `PantherTest/Toy.lean`
  nor the Minip module the plan sketches (§4 queue/clock/loops rows: `require` only) contains an
  `ensure`, so this is moot today; it is on record because the first `ensure` written into a ported
  module would silently lose its assertion id.
- **Cost.** Veil declines to do this upstream — "actions are not usually called in the internal
  mode, and extracting them would double the time spent in extraction" (the note above
  `specializeAndExtractInternalMode`). The tester pays that cost, and pays it for every action.
- **`runGenExtractCommand` is no longer called.** Nothing the command emits refers to
  `NextAct.extracted`, so running it would be dead build work; internal-mode extraction was measured
  to stand alone (`M.NextAct.extracted` is absent after `#gen_spec`, and the per-action extraction
  succeeds anyway), and the plan's "Executables (C3)" line, which had `#gen_tester` call
  `runGenExtractCommand`, is superseded. **Corrected by T2.2 (2026-08-25):** this bullet also
  claimed a knock-on — that `#gen_tester` no longer brings in a module-local
  `Inhabited (State FieldConcreteType)` — and that half is wrong. The instance exists either way;
  it is `scoped` to the module namespace, so `(default : Toy.State Toy.FieldConcreteType)` fails to
  synthesize at the root and resolves under `open Toy`. Its value is the record's field-wise type
  default (`= ⟨false⟩` for `Toy`, by `rfl`), *not* `after_init`'s post-state — the two coincide here
  only because `after_init` sets `x := false`. A test that needs `after_init`'s state must run it;
  a test that needs merely *a* state may write `⟨false⟩`, which `PantherTest/GenTester.lean` does so
  that it does not depend on the scoping either way.
- **`injectedBinders` is passed empty.** Veil derives them from `mod.sortNames`, and `#gen_tester`
  refuses modules with uninterpreted sorts or parameters, so the set is empty by construction.

### Ratified departures from the plan (R24, R25, R26)

- **R24 — `stateSyms` lists every state field, not only those the template mentions.** The plan
  (§4.2, decision DA-9) has the sampler pin "only fields the template references"; the command
  declares and lists *all* recognized state fields, and ruling R24 ratifies that. The uniform
  pinning costs one `declare-const` and one equality per field per query; the Gate-1 state-scaling
  probe (T7.1) prices it, and the decision is revisited if it scales badly.
- **R25 — `Extract.Module.assembleEnumerableTransitionSystem` is deliberately not called**, though
  the plan's "Executables (C3)" line lists it. Its `tr` enumerates `Enumeration.allValues` of a
  `Label` whose cardinality is 2^64 and up under the D17 convention (see #0b), and only
  `#model_check` consumes it. The tester never does.
- **R26 — a non-scalar state field is rejected, not silently dropped.** `stateSyms` and `readField`
  are built from the destructed `st.<field>` locals that have an `ArgSort`, so a relation or
  function field simply did not appear and the emitted `nctModule` claimed a state it could neither
  pin nor read. Every field of the `State` record — that is, every *mutable* component
  (`Veil/Frontend/DSL/Module/Util/StateTheory.lean:197`; immutable components become `Theory` fields
  and stay covered by the existing untracked-symbol rejection) — must be `Bool` or `BitVec k`.
  Measured on a module carrying `relation r : BitVec 2 -> Bool`:

```
#gen_tester: state field `r : BitVec 2 →
  Bool` is neither `Bool` nor `BitVec k`; the SMT-visible state must be scalar (AR-7)
```

### Rejected

- The brief's string search for `forall`/`exists`/`∀` — replaced by a structural walk over
  `Smt.Term` (`forallT`/`existsT`), plus rejection of `declare-sort`/`define-sort` (lean-smt's
  fallback for untranslatable types), of function-sorted `declare`s, and of any declared symbol
  that is not a tracked state field or parameter (the sampler could not pin it; a background-theory
  constant would otherwise float freely between samples).
- Running `#gen_tester` after `end M` from `namespace M` (the obvious probe shape) — impossible,
  see `getCurrentModule` above; `PantherTest/Toy.lean` must carry `#gen_tester [step, noop]` before
  `end Toy`.
- Declaring the missing symbols through lean-smt's `Smt.Translate.Bool` type translator — it is
  `scoped`, and activating a scoped attribute from inside an elaborator touches the environment;
  the two spellings are copied instead.
- A wrapper that keeps `simp` from closing an always-enabled goal — unnecessary once the polarity
  is `sat trace`'s.

Two facts this paragraph used to carry were both wrong and are both corrected above: that no
`Inhabited (State FieldConcreteType)` instance is in scope (it is, `scoped` to the module
namespace — see the `runGenExtractCommand` bullet), and that `exec` of `step` with `v = 2` returns
`[]` because a failed external `require` prunes (ruling R27: it returns
`[assertionFailure 0 { x := false }]`). Building states explicitly as `⟨false⟩` remains the habit,
now as a choice rather than a necessity.

## Entry #7 — the M2 gate: `#gen_tester`'s output pinned (T2.2)

`PantherTest/GenTester.lean` holds the three tests M2 gates on, plus one probe that produced a new
ruling. `#gen_tester [step, noop]` itself lives in `PantherTest/Toy.lean`, inside the module block
after `#gen_spec`, for the reason entry #6's "Rejected" list already gives.

**Equivalence — the M2 claim, measured.** 300 samples drawn through `Toy.step.template.smt` under
`Toy.step.template.paramSyms`, and 300 through the hand-written `PantherTest.Toy.stepTemplate`,
from seed 42. Both distinct-value sets are exactly `[4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15]` — the
eleven inhabitants of `BitVec 4` satisfying `v > 3 ∧ v ≠ 7` — so they are equal to each other and to
the reference set; every drawn value is legal, and the same seed reproduces the same list through
the generated template. The two templates disagree on every symbol name (`st.x`/`v` against
`Toy_x`/`step_v`) and on the whole shape of the assertion — `(not (not (and …)))` with `#b`-radix
literals and `(not (= …))`, against a flat `(and …)` with `#x`-radix literals and `distinct`;
no such difference reaches the value set, which is the point of comparing sets and not text. The
sampler is driven by the *emitted* `paramSyms`, not by a hand-copied `ArgSpec`, so the test
exercises the metadata `#gen_tester` produced.

**Rejection — the brief's expectation was inverted.** The T2.2 brief expected an action parameter
of type `Option Bool` to be refused by `#gen_spec`, on the strength of T0.3's `Nat` measurement, and
therefore expected `#gen_tester`'s own parameter check to be unreachable that way. Measured: it is
the other way round. `Option Bool` is *finite*, so the `Veil.Enumeration` and
`Veil.FinEncodableInjOnly` deriving handlers that reject `Nat` derive for it without complaint and
`#gen_spec` succeeds silently; the rejection is `#gen_tester`'s alone:

```
#gen_tester: parameter `o : Option Bool` of `f` is neither `Bool` nor `BitVec k`
```

T0.3's row stands as written — it measured `Nat`, and `Nat` is infinite. What does not follow from
it is the general claim that a non-scalar parameter type dies at `#gen_spec`.

**Quantifier rejection needs a load-bearing bound variable.** The first probe wrote
`require ∀ w : BitVec 4, w = w → v > 3`, and `#gen_tester [q]` *accepted* the module: the `veil_bmc`
prefix's simp sets discharge a quantifier whose body does not use the bound variable, so nothing
quantified ever reaches the SMT term and the probe measures nothing. `require ∀ w : BitVec 4,
v + w ≠ 0` survives, and the guard reaches the intended error:

```
#gen_tester: template for `q` contains a quantifier; flatten the spec
```

**Replay ids are stable, their `line:column` is not.** `assertionInfo` renders
`{procedure}:{line}:{column}` against `PantherTest/Toy.lean`, so any edit to that file's preamble
moves it. Measured from `PantherTest/Toy.lean` as it now stands, `assertionInfo 0` is
`some "step:30:2"`, and line 30 is exactly where `step`'s `require` sits — the rendered line is the
`require`'s own file line, nothing subtler. Entry #6's table reports `step:12:2` for the same id;
that number came from a scratch probe file, not from `PantherTest/Toy.lean`, whose `require` was at
line 24 when the table was written. The id `0` and the procedure name `step` are the stable part, so
the guards in `PantherTest/GenTester.lean` print only those.

### Ruling R28 (2026-08-25) — a body `assert` is an enabledness conjunct

The enabledness formula is `¬ act.ext.wp ⊤ ⊥` with `⊥ = fun _ _ _ => False` standing for
"an assertion failed", so a body `assert` constrains the emitted template exactly as a `require`
does. Measured on a module whose action is `require v > 3; assert v ≠ 7`:

```
(assert (not (not (and (bvugt v #b0011) (not (= v #b0111))))))
```

`(not (= v #b0111))` is the `assert`, and it sits where `step`'s template carries the trailing
`(not false)` — that conjunct *is* the failure continuation, in the case where nothing asserts.

Two consequences, both intended. The sampler never draws a label violating the spec's own
`assert`s: an `assert` is part of "enabled". Replay is unaffected — internal-mode extraction still
raises each violation separately, and `require` and `assert` carry distinct ids resolving to their
own source positions (`v = 2` ↦ id 0, the `require`; `v = 7` ↦ id 1, the `assert`; `v = 5` ↦
`success`). So an `assert` is unreachable from a *sampled* label and reachable from a *replayed*
one, which is the asymmetry the oracle wants.

Backed by `PantherTest/GenTester.lean` module `ProbeAssert` and its two `#guard_msgs`.

## Entry #8 — the oracle, the run artifacts, and the enabled set (T3.1–T3.3)

### `tester.log` markers: `>` is generated, `<` is received — and §4.2 still has them backwards

Ivy's shared log parser keys on a line's first character (`$IVY/_shared.py:19`,
`PROTOCOL_ACTIVITY_PATTERN = re.compile(r"^[<>]\s", re.MULTILINE)`), so the Veil tester writes the
same two markers and one parser serves both testers. The direction each denotes is `>` for an event
the tester **generated** and `<` for one it **received**, as ruling R4 fixed and as this plan's own
task T3.2 text states.

`docs/panther/plan.md` §4.2 contradicts that in two bullets — "**Send:** … → log `< act(args)`" and
"**Receive replay:** … log `> event(args)`" — both of which are the reverse. Row R-10 of the review
table records the direction as "aligned", but §4.2 was never edited to match. `Direction.marker` in
`Panther/Nct/Trace.lean` follows R4, and `PantherTest/Trace.lean` pins the rendered log
(`log > step(v=5) | < ack(id=1)`) so the reversal cannot creep back in through the implementation.
§4.2's prose remains to be corrected.

### `Toy.step`'s enabled set has eleven members, not twelve (ruling R19, measured)

`require v > 3 ∧ v ≠ 7` over `BitVec 4` translates to `bvugt`, leaving {4, 5, 6, 8–15} — eleven of
sixteen. Task T3.3's brief asserts `enabled.length = 12`; the measurement is 11. The guard does not
write the set out a third time (`PantherTest/Sampler.lean` has `allowed`, `PantherTest/GenTester.lean`
has `legalValues`, already tied together by a `#guard`); it asserts the enumerated values *are*
`(List.range 16).filter allowed`.

The cross-check itself: 100 labels drawn from `Toy.step.template` (seed 42) through
`Sampler.sample`, each rebuilt into a `Toy.Label` by `nctModule.mkLabel "step" true 0`, drew 11
distinct values and every one of them was in the enumerated set. Sampling and enumeration — the
translated SMT guard on one side, Veil's internal-mode extraction on the other — agree on `Toy`.
Membership is decided by `BEq Toy.Label`, which resolves through core's `instBEqOfDecidableEq`:
`#gen_spec` derives `DecidableEq` for `Label` but not `BEq`.

### Three Lean v4.28 facts the artifact writer needed

* **There is no `Lean.ToJson UInt32`.** `Verdict.exitCode` is a `UInt32` because it is a process
  exit code, so `trace.json`'s `exit_code` is emitted as `toJson v.exitCode.toNat`.
  `#check (inferInstance : ToJson UInt32)` fails with "failed to synthesize instance".
* **`IO.FS.createTempDir : IO System.FilePath` exists**, so the artifact round-trip test bakes in no
  path at all: it creates a directory, writes the three files, reads them back, and calls
  `IO.FS.removeDirAll`. Nothing lands inside the repository and nothing is machine-specific.
* **A `\` line continuation is not accepted inside a string interpolation's `{…}`** —
  `unexpected token '\'; expected term`. Hoist the expression into a `let` and interpolate the name.

### `final_state` is an explicit field, not a derivation

`RunLog.finalState` is a `Json` field that every `logAt` advances to the newest event's post-state.
Deriving it from `log.events.back?` instead would have been equivalent *only* while a run ends on an
event; a run that ends between events (a timeout, a malformed datagram) has a final state and no
final event. The field keeps that case expressible, and a caller that logs its last event still
needs to do nothing.

Backed by `Panther/Nct/{Oracle,Trace,Enumerate}.lean` and `PantherTest/{Oracle,Trace,Enumerate}.lean`.

## Entry #17 — `sat trace` cannot run on a module with `BitVec` state (T4.1, M4a blocker)

The minip port (`Panther/Protocols/Minip/Spec.lean`) elaborates completely — state, `after_init`,
all six actions, the `queue_tags` invariant and `#gen_spec` — with no errors and no warnings. The
`sat trace [ping_exchange]` at the end does not run. This entry records why, since the answer is a
Veil-side defect and not a property of the port.

### Reproducer

Three lines of module suffice; the widths and the trace body are irrelevant.

```lean
veil module P
individual q : BitVec 4
#gen_state
after_init { q := (0 : BitVec 4) }
action bump (generating : Bool) { q := (1 : BitVec 4) }
invariant [t] True
#gen_spec
sat trace [tr] { bump }
end P
```

Outcome: `Verification error`, followed by `Application type mismatch: … implies_congr_ctx
(Eq.refl (f ≥ 0)) … but is expected to have type f ≥ 0 → ?q₁ = ?q₂`.

`BitVec` action *parameters* are unaffected: a Bool-state module taking `(v : BitVec 4)` reaches the
solver. So is `#gen_spec` — the minip module's own discharges cleanly under `lake build`.
`#check_invariants` was only probed under `lake env lean` (see the methodological note below), so its
status is unverified.

### Mechanism

`TraceDischarger.fromAssertion` elaborates `by veil_bmc` against the trace VC
(`Veil/Frontend/DSL/Module/VCGen/Trace.lean:90`). `elabVeilBmc`
(`Veil/Frontend/DSL/Tactic.lean:1334`) expands to

```
veil_simp only [nextSimp]; veil_simp only [↓ existsQuantifierSimpGuarded]; veil_intros;
veil_destruct; dsimp […]; veil_simp only [smtSimp]; dsimp […]; veil_smt
```

`veil_destruct` with no restriction destructs every structure-typed hypothesis that is not in
`hypTypesToSkipDestruct` (`Tactic.lean:328`, checked at `:473`). `BitVec` is a structure wrapping
`Fin`, which wraps `Nat` plus a proof, so after `st0 : State` is destructed each `BitVec` field is
destructed again into `BitVec.mk (Fin.mk val isLt)`. The goal then *mentions* the `isLt` proofs,
and lean-smt's `Preprocess.embedding` step (`.lake/packages/smt/Smt/Tactic/Smt.lean:184`), which
rewrites `Nat` to `Int` under `f ≥ 0` hypotheses using `Int.toNat_of_nonneg`, cannot build a
congruence proof for a proposition whose proof terms it is simultaneously retyping.

### Why this reads as a defect rather than a limitation

`veil_bmc` is the only place in Veil that calls `veil_destruct` unrestricted. Every other call site
narrows it — `veil_destruct only [And, Exists]` at `Tactic.lean:551` and `:1307`. `veil_bmc`'s own
docstring (`Tactic.lean:259-262`) describes step 2 as "Destructing existentials and conjunctions",
which is what the narrowed form does and what the bare form does not.

### Candidate fix — NOT applied (`Veil/` is out of scope for T4.1) and NOT fully verified

Add `` `BitVec `` (and `` `Fin ``) to `hypTypesToSkipDestruct` (`Tactic.lean:328`). That list is
re-checked on every recursive pass, which matters: the alternative spelling `veil_destruct without
[BitVec]` would *not* work, because the recursive call at `Tactic.lean:486` passes `onlyStructs`
but drops `excludedStructs`, so the exclusion is lost exactly when the freshly-created `BitVec`
field hypotheses are visited.

What was measured, in a hand-written `by { … }` block on the same trace (the trace syntax accepts a
trailing proof term, `TraceLang.lean:65`): replacing the bare `veil_destruct` with
`veil_destruct th st0 st1 st2 st3` + `veil_destruct only [Exists, And, Inhabited]` — destruct the
state records but not their `BitVec` fields — **removes the congruence failure**. It does not yield
a verdict: `veil_smt` then reports `cannot translate Type`
(`.lake/packages/smt/Smt/Translate.lean:170`). That second error may be an artifact of the
hand-written block being an incomplete stand-in for `veil_bmc`, or a second obstacle behind the
first. Until the fix is applied inside `veil_bmc` and the trace re-run, treat the BitVec skip as a
*necessary* step of unknown sufficiency.

### Methodological note

`lake env lean <file>` is not a usable oracle here. It has no native cvc5
(`Could not find native implementation of external declaration 'cvc5.TermManager.new'`), and that
uncaught C++ exception aborts the process — so the first command that reaches the solver kills the
run before any later async discharger reports. Two earlier conclusions drawn that way ("`unsat
trace` is unaffected", "the failure depends on the invariant") were artifacts of exactly this and
do not hold. Use the LSP or `lake build`.

### Ruling R30 (2026-08-25) — `sat trace [ping_exchange]` dropped from the minip spec

The parent ruled to drop the `sat trace [ping_exchange]` block from `Spec.lean` entirely rather than
carry it forward failing. The M4a gate is redefined as `#gen_spec` succeeding (already true); the
vacuity evidence this trace was meant to provide moves to T4.2's executable 3-step exchange test.
This entry — the reproducer, mechanism, and candidate fix above — stands as the upstream bug-report
candidate for the `veil_bmc`/`hypTypesToSkipDestruct` defect, independent of whether the minip port
ever re-adds a `sat trace`.

## Entry #18 — `#check_invariants` is broken by a `BitVec` field *in the invariant* (T4.2)

Entry #17 left `#check_invariants` explicitly unverified ("looked unaffected too, but only under
`lake env lean`, so treat it as unverified"). It is verified now, and it is broken — by a mechanism
independent of #17's.

### Measurement on the real module

`#check_invariants` appended to `Panther/Protocols/Minip/Spec.lean` after `#gen_spec` reports
`6 verification conditions could not be discharged automatically`:

```
Initialization must establish the invariant:
  doesNotThrow ... ✅
  queue_tags ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  frame_timestamp_handle
    doesNotThrow ... ✅
    queue_tags ... 💥
      Exceptions:
        frame_timestamp_handle_queue_tags_0_WP, frame_timestamp_handle_queue_tags_tr_0_TR
          incorrect number of universe levels instPowNat
```

— and identically for `frame_pong_handle`, `frame_ping_handle`, `ping_packet_event`, `finalize` and
`client_send_event`. Two features of that output are load-bearing:

* The **initialization** VC and every **`doesNotThrow`** VC pass. Only the six *inductiveness* VCs
  explode, and each names both its `_WP` and its `_tr_0_TR` form.
* **`finalize` fails too**, and `finalize`'s body is `pure ()`. An action that writes nothing cannot
  break an invariant, so the exception is thrown while *constructing* the VC, not while discharging
  a genuine proof obligation. Nothing about the minip actions is implicated.

### Minimization — the trigger is the invariant, not the state field

The obvious guess (from #17) is "a `BitVec` state field poisons the module". That guess is **wrong**,
and the correction matters for anyone deciding whether their module is affected. Four probes, each a
complete module with one `Bool` field, one action, and `#check_invariants`:

| Probe | `BitVec` field present | Invariant mentions it | Action writes it | Result |
|---|---|---|---|---|
| `ProbeBoolOnly` | no | — | — | ✅ passes |
| `ProbeBoolBv` | `t : BitVec 8` | no (`p ∨ ¬ p`) | no | ✅ **passes** |
| `ProbeB` | `t : BitVec 8` | no (`p ∨ ¬ p`) | yes (`t := 0x01`) | ✅ **passes** |
| `ProbeA` | `t : BitVec 8` | yes (`p → (t = 0x01 ∨ t = 0x02)`) | **no** | 💥 fails |
| `ProbeBvInv` | `t : BitVec 8` | yes | yes | 💥 fails |

So the trigger is **an invariant that mentions a `BitVec`-valued state field**. Merely declaring one
is harmless, and so is writing one from an action. `ProbeA` is the sharpest form: the action never
touches `t`, yet the VC that claims `bump` preserves `p → (t = 0x01 ∨ t = 0x02)` still explodes.

The failing probe, verbatim and complete:

```lean
veil module ProbeA
individual p : Bool
individual t : BitVec 8
#gen_state
after_init { p := false; t := (0 : BitVec 8) }
action bump (generating : Bool) (now_ms : BitVec 64) { p := true }
invariant [tags] p → (t = 0x01 ∨ t = 0x02)
#gen_spec
#check_invariants
end ProbeA
```

`instPowNat` is `Nat`'s `Pow` instance; `BitVec`'s size arithmetic goes through `2 ^ n`, and the VC
builder re-elaborates the invariant's terms without carrying the instance's universe levels. This is
a **second, independent** upstream `BitVec` defect: #17's candidate fix (`hypTypesToSkipDestruct`
covering `BitVec` in `veil_destruct`) does not touch the `#check_invariants` path, and fixing this
one would not unblock `sat trace`. Both belong in the same upstream report, as two items.

### `queue_tags` is hand-checked inductive

Since the machine cannot check it, the argument is recorded here and must be re-checked by hand
whenever an action touching `queued_tag` or `queued_data_present` changes. The invariant is
`queued_data_present → (queued_tag = 0x01 ∨ queued_tag = 0x02)`.

| Action | Effect on the two fields | Preserves? |
|---|---|---|
| `after_init` | `queued_data_present := false` | vacuously — antecedent false |
| `frame_ping_handle` | `queued_data_present := true`, `queued_tag := 0x01` | yes — consequent's left disjunct |
| `frame_pong_handle` | `queued_data_present := true`, `queued_tag := 0x02` | yes — consequent's right disjunct |
| `ping_packet_event` | `queued_data_present := false` | vacuously |
| `frame_timestamp_handle` | touches neither | yes — both fields unchanged |
| `client_send_event` | touches neither | yes — both fields unchanged |
| `finalize` | `pure ()` | yes |

Every action either falsifies the antecedent or sets `queued_tag` to one of the two listed values,
and the two that do neither write neither field. The invariant is inductive.

### Scope

`#check_invariants` is **not** on the M4b gate — the spike gates on `#gen_spec`, `#gen_tester` and
the executable exchange — so this blocks no milestone. It is recorded because it removes the last
route by which the minip port could have been machine-verified, and because it converts the port's
one invariant into a hand-maintained obligation.

## Entry #19 — theory immutables in `#gen_tester` templates (T4.2; rejected, then ruling R32)

The minip Ivy export list is four actions. As first measured, `#gen_tester [frame_ping_handle,
frame_timestamp_handle, ping_packet_event, client_send_event]` emitted templates for the first two
and rejected the last two, verbatim:

```
#gen_tester: template for `ping_packet_event` declares `th.client_ep`, which is neither a state
  field nor a parameter of the action
#gen_tester: template for `client_send_event` declares `th.request_len`, which is neither a state
  field nor a parameter of the action
```

Measured one action at a time, so both errors are the *first* rejection each action produces rather
than an artifact of ordering.

**Ruling R32 (2026-08-25) closed this, and it is now closed in the tree: all four actions carry a
template.** The rest of this entry records the mechanism, why the ruling went the way it did, and
what the fix does and does not cover.

### Mechanism of the original rejection

`ping_packet_event` guards on `require src = client_ep` / `require dst = server_ep`;
`client_send_event` on those plus `require end_ ≤ request_len`. `client_ep`, `server_ep` and
`request_len` are `immutable individual`s, so Veil puts them in `Theory`, not `State`
(`Veil/Frontend/DSL/Module/Util/StateTheory.lean:197`), and after `veil_destruct only [Theory,
State]` they appear in the goal as `th.client_ep`, `th.server_ep`, `th.request_len`.

`templateFor` collected them happily — they are SMT-visible scalars and land in `visible`. The
rejection was one level up, in `elabGenTester`:

```lean
let fields := mod.signature.filterMap fun sc => (find (Name.append `st sc.name)).map (sc, ·)
let tracked := fields.map (·.2) ++ #[generating, now] ++ params
```

Every candidate was looked up under an `st.` prefix, so an immutable could never match, and
`checkCommand`'s `.declare` arm threw on the first `th.<f>` it met.

### Ruling R32 (2026-08-25) — a theory immutable is a legitimate template symbol

`th.client_ep` is a `BitVec 48` constant and `th.request_len` a `BitVec 16` — exactly the shape
the sampler already pins for `st.<f>`, and their values are known to the runtime, which holds the
`Theory` instance it passes to `Oracle.runLabel`. There was never a solver-side difficulty. The
alternative — redefining the M4b gate around the two theory-free actions — was rejected:
guarding a generated event on an immutable endpoint is the normal shape for a protocol tester, so
the QUIC and BGP ports would hit the same wall immediately, and a tester that can generate neither
a packet nor a send is most of a minip client tester missing.

What landed:

* `ActionTemplate.theorySyms : Array (String × String × ArgSort)` — `(SMT symbol,
  theory field name, sort)`, populated for **every** immutable of the module, mentioned by the
  assertion or not, on the same all-fields terms `stateSyms` already used. This is not cosmetic
  consistency with R24: `theorySyms` is derived from the destructed locals, so it lists all four
  immutables on every template; a consumer iterating it and calling `Session.sym!` would throw on
  any symbol the template did not declare. Declaring the unmentioned ones is what makes the array
  usable at all. (`frame_ping_handle` mentions none of the four, and its template declares all
  four.)
* `NctModule.readTheoryField : ρ → String → Option Value` — the `Theory`
  counterpart of `readField`, emitted as a match over `mod.immutableComponents`, so a binder reads
  values back through the emitted metadata rather than a hand-copied table.
* `elabGenTester` tracks `th.<f>` exactly as it tracks `st.<f>`, so `checkCommand` accepts it and
  the injected `declare-const`s cover it.

**Binding cadence is the content of the ruling.** Theory is constant for a whole run, so the
runtime binds `theorySyms` **once** when the session is opened. State is re-bound whenever the
runtime moves on, and both are asserted at the solver's base scope, outside the push/pop
`Sampler.sample` does per proposal. `PantherTest/MinipTemplates.lean`'s `bindTheory` is that
once-per-session call.

### Still rejected: a non-scalar theory field

`templateFor` now carries a theory guard mirroring the R26 state guard, and with the same wording,
so the two remain greppable as one policy:

```
#gen_tester: theory field `f : T` is neither `Bool` nor `BitVec k`; the SMT-visible theory must be
  scalar (AR-7)
```

Genuinely unknown symbols are still rejected too; `checkCommand`'s message now reads "which is
neither a state field, a theory immutable, nor a parameter of the action".

### What the fix bought M4b — measured

Four templates, each with four `theorySyms`. `ping_packet_event` takes five free parameters
(`src`, `dst`, `tag`, `data`, `ts_time`), which is also the first real exercise of the `paramSyms`
ordering path — every template sampled before this one had exactly one parameter.

```
packet-from-init-disabled true; packet-forced true; packet-executes ok
send-in-range true; send-executes ok
```

From the explicit post-`after_init` state with `client_ep = 0x0a0000014deb`,
`server_ep = 0x0a000002115f`, `ping_word = 0x70696e67`, `request_len = 4`:

* `ping_packet_event` sampled from `initState` is disabled (`none`) — both queue flags are
  false.
* sampled from `st2`, after the ping and the timestamp are queued, 20/20 draws are the single
  forced tuple `src = client_ep`, `dst = server_ep`, `tag = 1`, `data = 0x70696e67`,
  `ts_time = 5`: the queue contents force three parameters and the two theory endpoints force the
  other two.
* that sampled tuple, handed back to `nctModule.mkLabel` and replayed against the spec from `st2`,
  returns `.ok` — the sampler and the oracle agree on the same label.
* `client_send_event` sampled from `initState` draws `end_` inside its window
  `ping_length (0) < end_ ≤ request_len (4)` on 20/20 draws, with both endpoints forced; the
  claim pinned is membership, since which of `{1,2,3,4}` cvc5 returns is a function of the seed and
  of its model construction, not of the spec.

The executable 3-step exchange R30 asked for is unchanged and still passes, negative control
included — replacing `src` with `0` still resolves to `Spec.lean`'s `require src = client_ep`.
It no longer stands in for the sampling assertion, which is now made directly.

## Entry #21 — `after_init` becomes `NctModule.init` (T5.0)

### What `#gen_spec` leaves behind, and what it does not

`#gen_spec` on `Minip` defines `Minip.initializer`, `Minip.initializer.ext` and `Minip.Init`. None
of the three is executable: the first two are `VeilM` terms awaiting extraction and the third is
the initial-state *predicate* the invariant VCs use. `Minip.initializer.ext.extracted` — the name
Veil's own extraction machinery produces — is absent, because upstream `#gen_spec` never runs
`specializeAndExtractInitializer`. Only two paths do: `#extract`, whose `elab_rules` calls
`specializeAndExtract` (`Veil/Frontend/DSL/Action/Extract.lean:277`, `:290`), and the model
checker's `Module.ensureExecutableModelCheckerDefinitions`, which reaches the same command through
`Extract.runGenExtractCommand` (`Veil/Frontend/DSL/Module/Elaborators.lean:356-366`). Measured
directly on a module that runs `#gen_spec` and nothing else: `ProbeBv64.initializer` `true`,
`ProbeBv64.initializer.ext` `true`, `ProbeBv64.Init` `true`,
`ProbeBv64.initializer.ext.extracted` **`false`**.

So before this task the only value of type `Minip.State Minip.FieldConcreteType` a runtime could
name was `default`, and `default` zeroes every field. Minip's `after_init` ends
`ping_data := ping_word`, so a run seeded from `default` would begin with `ping_data = 0` and the
ping sampler would draw `0` instead of the ping word — the exact reason
`PantherTest/MinipTemplates.lean` spells `initState` out by hand instead of writing `default`.
Decision D18 rules that the runtime must obtain the initial state by *running* `after_init`.

### The extraction

`#gen_tester` now performs the initializer extraction itself, immediately after the internal-mode
extraction of the actions:

```lean
def extractedInitializerName : Name :=
  Veil.toExtractedName (Veil.toExtName Veil.initializerName)

def extractInitializer (mod : Veil.Module) : CommandElabM Unit := do
  unless (← getEnv).contains (mod.name ++ extractedInitializerName) do
    Veil.Extract.specializeAndExtractInitializer (injectedBinders := #[])
      (extraDsimpsForSpecialize := #[]) (κ := mkIdent ``Std.Format) (useWeak := false) mod
```

`injectedBinders`, `extraDsimpsForSpecialize`, `κ` and `useWeak` are the `variable` binders of
`section Extraction` (`Extract.lean:173-175`), so they are named arguments preceding `mod`, exactly
as `extractInternalMode` passes them. `intoMonadicActions` is *not* among them:
`specializeAndExtractInitializer` fixes it to `true` in its own body (`:248`), which is what makes
the result a `VeilMultiExecM` rather than a partial `ConstrainedExtractResult`. Its signature,
measured:

```
Minip.initializer.ext.extracted : (ρ σ : Type) →
  [σ_sub : IsSubStateOf (Minip.State Minip.FieldConcreteType) σ] →
    [ρ_sub : IsSubReaderOf Minip.Theory ρ] → Veil.VeilMultiExecM Std.Format ℤ ρ σ PUnit.{1}
```

— the same `(ρ, σ)` prefix the per-action extractions take, so the emission spells it
`($extracted $theoryT $stateT)` like `nctModule.exec` does.

Mode: the initializer is extracted through `.ext` (external), where ruling R27 has the *actions*
extracted in internal mode so a failed `require` raises `assertionFailure` instead of pruning the
path. The distinction has nothing to bite on here — `after_init` carries no `require` — and the
name `specializeAndExtractInitializer` produces is fixed to the `.ext` one regardless.

### The emitted field

```lean
      init := fun th =>
        (Veil.Extract.extractValidStates ($(mkIdent extractedInitializerName) $theoryT $stateT) th
          default).findSome? id
```

`default` here is the module-scoped `Inhabited (State FieldConcreteType)` instance, in scope
because `#gen_tester` elaborates inside the module block; outside it, `Inhabited (Minip.State
Minip.FieldConcreteType)` does not synthesize at all. It is the *seed* handed to `after_init`, not
the answer, and two measurements say it does not leak into the answer:

* the outcome list is a **singleton**, and its single element is a success —
  `(extractAllOutcomes MInit th st).length = 1`, `(extractValidStates MInit th st).map (·.isSome)
  = [true]` — so `findSome? id` is picking the only outcome there is, not the first of several;
* run from a **junk** pre-state (`ping_frame_pending := true`, `queued_tag := 0xff`,
  `queued_data := 0xdeadbeef`, `ping_data := 0xcafebabe`, … — every field the opposite of
  `initState`'s), the result is byte-identical to `initState`, `ping_data = 0x70696e67` included.
  Minip's `after_init` assigns all fourteen state fields, so the seed is inert.

The guard in `PantherTest/Init.lean` pins both modules at once: `Toy.nctModule.init {}` gives
`some false` for `x` (`Toy`'s `Theory` is fieldless, so `{}` constructs it), and
`Minip.nctModule.init th` compares equal to the hand-written `initState` through
`nctModule.stateJson`. The two are now redundant by construction — which is the point: `initState`
stops being an unchecked hand transcription of the `after_init` block and becomes a cross-check
against it.

### Side effect: an emitted template's `declare-const` order is a function of elaboration history

Inserting `extractInitializer mod` ahead of the template loop permuted the `declare-const` lines of
`Minip.frame_ping_handle.template.smt` and `Minip.client_send_event.template.smt`. The symbol set,
the sorts and the assertion are identical in both; only the order of the declarations lean-smt
itself emits moved. The order comes from `Smt.genUniqueFVarNames` / `Smt.prepareSmtQuery`
(`Panther/Nct/Elab/GenTester.lean:178-179`), which name free variables in an order that depends on
how many were created earlier in the file — so *any* command run before the template loop permutes
it.

The new order is deterministic: two full re-elaborations of `Panther/Protocols/Minip/Spec.lean`
(touching `GenTester.lean` between them) produce byte-identical output. SMT-LIB declarations are
unordered, so nothing about the sampled set changes, and every sampling guard in
`PantherTest/MinipTemplates.lean` still passes untouched. The two snapshots at `:223` and `:261`
were therefore **re-pinned to the new order, not relaxed** — they still compare the full text
verbatim. Anyone adding a command to `elabGenTester` before the `for act in listed` loop should
expect to re-pin them again, and should check that the diff is a permutation before doing so.

## Entry #23 — the loopback verdict table, first run (T5.4, M5 gate)

The eight-case table in `PantherTest/Loopback.lean` matched its `#guard_msgs` snapshot on the
**first** execution — no change to `Runtime/Udp.lean`, `Runtime/Loop.lean` or `Scheduler.lean` was
needed. That is the first time the UDP runtime, the weighted scheduler and the main loop have run
at all; every prior gate exercised the sampler and oracle in process.

```
functional             pass
pongAsPing             spec_violation:frame_ping_handle
truncated13            malformed_wire
noTimestamp5           malformed_wire
doublePong             spec_violation:frame_pong_handle
unsolicitedAfterFirst  spec_violation:frame_pong_handle
garbageByte            pass
slow3500               spec_violation:frame_pong_handle
```

`PantherTest.FakeServer` compiled in 485 ms; `PantherTest.Loopback` in 10 s, which is the whole
eight-case run (40 iterations each, one of them deliberately sleeping 3.5 s). Plan risk 1 is
therefore closed: the dedicated-thread receiver reaching the main loop through
`Std.CloseableChannel` behaves as the toolchain sources said it would, and the `Async.toIO` fallback
recorded in T5.1 Step 4 was not needed. `doublePong` resolved at 40 iterations, so D28's estimate
held and no bump to 80 was required.

### Two environment facts, neither a defect in the tester

**The `#eval` needs permission to open sockets.** Under a restricted sandbox the build fails with

```
error: PantherTest/Loopback.lean:37:0: operation not permitted (error code: 4294967295)
```

and `#guard_msgs` then reports a snapshot mismatch whose `+` side is that same error. The mismatch
is a symptom, not the cause — the elaborator runs the `#eval`, so the sockets are opened at *build*
time. Build this module with socket access or the M5 gate cannot be evaluated.

**The macOS host binary is `SIGKILL`ed at startup.** `.lake/build/bin/panther_veil_minip --help`
exits 137 with no output, with or without a sandbox, on both `--help` and no arguments. It is not a
signing problem: the binary is `Mach-O 64-bit arm64`, adhoc/linker-signed, and `codesign -v` passes.
`main` handles `--help` on its first line (`Main.lean:91`), so the process dies before Lean's
runtime initialises rather than anywhere in the CLI.

This does not gate M5 and is not worth chasing: the host binary is scaffolding. The artifact that
ships is the **Linux** binary built inside the tester image, and the loopback evidence above comes
from the `#eval`, which runs in the elaborator and never touches this executable. The
`panther_veil_minip --help` check therefore moves into the container (Part IV Task 6 Step 1,
`docker run --rm panther_veil:dev "/opt/panther_veil/panther_veil_minip --help"`), which is also
where `panther_ivy` proves its own binary. Revisit the macOS kill only if the same symptom appears
in-container.
