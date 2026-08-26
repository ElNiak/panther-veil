# NCT-in-Lean 4 Spike (`panther_veil`) — Part III: M5–M7 Implementation Plan (2026-08-26)

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Turn the in-process minip sampler that exists today into a running UDP tester (`panther_veil_minip`), wire it into PANTHER as the `panther_veil` plugin, repair the minip IUT plugin so that both the Ivy baseline and the new tester actually run, and produce the §9 go/no-go measurements memo.

**Architecture:** Three additions to the fork's `Panther/` namespace — an executable initializer emitted by `#gen_tester` (`NctModule.init`), a libuv UDP runtime (receiver thread → `Std.CloseableChannel` → Ivy-parity weighted main loop) and the minip CLI — then the Python glue (`panther_veil.py`, `Dockerfile`), the minip IUT repair + mutant variants in PANTHER, and a measurement harness under `$FORK/scripts/measure/`. Everything already decided in Part I of the 2026-08-21 plan (D1–D17, §4, §8) stays as is; the port diary's rulings R24/R27/R32 and entry #20 are folded in below.

**Tech Stack:** Lean `leanprover/lean4:v4.28.0` (fork `lean-toolchain`), Veil @ `300c305e` + the fork's `typeExprToSyntax` patch, lean-cvc5 `ef0efbf` (cvc5 1.3.2), lean-smt `v4.28.0-for-veil-experimental`, `Std.Internal.IO.Async` (UDP/Select/Timer), `Std.CloseableChannel`; Python 3.10+ / Pydantic / Jinja2 (PANTHER), Docker; `lean-lsp` MCP + `lean4` skills.

**Spec:** Part I of `docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md` (design, D1–D17, §3.6 API surface, §8 adversarial dispositions) and `docs/superpowers/specs/2026-08-20-nct-lean4-feasibility.md` §9 (the gates). This file supersedes that plan's tasks T5.1–T7.3 and adds T5.0 and T6.0; its Part II tasks T0.1–T4.4 are done and untouched.

## Global Constraints

- Shell variables for every session (note the **corrected `$IVY`**: the worktree now has its own `panther_ivy` submodule clone on branch `fix/minip-baseline` with the baseline-repair commits `6d2f82c2`, `dde888df`, `af93acea`; the `master` checkout the 08-21 plan pointed at is still at `83f2e591` and lacks them):
  ```bash
  export PANTHER=/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/.claude/worktrees/lean-tester
  export FORK=$PANTHER/panther/plugins/services/testers/panther_veil
  export IVY=$PANTHER/panther/plugins/services/testers/panther_ivy
  export PP=$PANTHER/panther/plugins/services/iut/minip/ping_pong
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- Lean builds: **always `lake build -R -KskipWidget=1 <targets>`** — Lake stores `-K` options in the lakefile trace and silently ignores a bare `-K` on an already-configured workspace (`$FORK/lakefile.lean:94-96`, CI `panther.yml`). Targets: `Panther PantherTest panther_veil_minip`. Never bare `lake build`.
- Lean MCP: the `lean-lsp` server needs a project path before `lean_run_code` works ("No valid Lean project path found") — call `lean_diagnostic_messages` or `lean_local_search` with an absolute path under `$FORK` first, once per session. Fallback probe: write a snippet to `$TMPDIR/x.lean` and run `cd $FORK && lake env lean $TMPDIR/x.lean` (≈10 s; measured 2026-08-26).
- SMT-visible spec: `BitVec k`/`Bool`/enums only; every exported/replayed action leads with `(generating : Bool) (now_ms : BitVec 64)` (D17). Unchanged.
- Runtime obligations from the port diary: `now_ms` is a **monotonic count of milliseconds since tester start** (`IO.monoMsNow − t0`), never a wall-clock read (entry #20: `BitVec 64` subtraction wraps). `tester.log` markers: `>` generated, `<` received (`Trace.Direction.marker`, entry #8; the 08-21 plan's §4.2 prose has them reversed and is corrected in Step 0).
- Ivy parity (normative): weighted draw with the +5.0 idle weight and immediate redraw on a disabled action (not counted); one counted iteration per generated event **and** per processed datagram (I1); frame dispatch by tag; no deadlock verdict; exit 3 only on the wall clock.
- Exit codes: 0 pass, 1 IUT violation (`spec_violation`/`malformed_wire`), 2 tester bug, 3 timeout; PANTHER reads `/app/logs/panther_veil/trace.json`, never the exit code.
- Commits: one logical change per commit, conventional messages, `git add <explicit paths>` (never `-A`/`.`), never `--no-verify`; PANTHER `docs/` is gitignored → `git add -f`; the fork's `.gitignore` ignores `*.json` → measurement fixtures/results use `.jsonl`/`.txt` or `git add -f`. Three repositories commit separately: fork (`$FORK`, branch `feat/spike`), PANTHER (`$PANTHER`, branch `worktree-lean-tester`), panther_ivy (`$IVY`, branch `fix/minip-baseline`); bump the PANTHER submodule pointer of the fork after each fork task, and of panther_ivy only when its branch is merged upstream (08-21 plan T0.6 Step 8).
- Docker / `panther run` / `git push` need the sandbox off or the user: the executor asks; never bypasses hooks.
- Python: run pytest as `pytest <path> -q --no-cov` (pyproject adds `--cov-fail-under=70`, which fails a targeted run).

---

## 1. Context

The worktree `lean-tester` carries the NCT→Lean 4 spike. Since the plan was approved on 2026-08-21, milestones M0–M4b have landed (82 ticked steps; the fork `ElNiak/panther-veil` has 30 commits on `feat/spike` @ `8038d41`, 2,657 lines of Lean under `Panther/` + `PantherTest/`, a 1,062-line port diary with rulings R13–R32, and one Veil-internal patch in `Veil/Frontend/DSL/State/Types.lean`). The M4b gate is met: `PantherTest/MinipTemplates.lean` shows the sampler drawing legal minip packets in-process for all four exported actions.

What remains is M5 (runtime + CLI + loopback), M6 (PANTHER glue, image, IUT variants, end-to-end run) and M7 (measurements + memo), plus the still-open M0 gate: the Ivy baseline validity run (08-21 plan T0.6 Step 7). Five attempts on 2026-08-25 never reached Ivy; the last one (`outputs/2026-08-25_21-13-26`) died at environment setup with `'ServiceCommandBuilder' object has no attribute 'set_output_redirection'` — a bug in PANTHER's minip IUT plugin (`$PP/ping_pong.py:295`), behind which two more IUT-side defects wait (the buildx Dockerfile compiles nothing; the server command carries no bind address). These same defects block the M6 end-to-end run, so they are repaired first (T6.0).

Two facts invalidate the original T5.x sketches and are fixed here: after `#gen_spec` there is **no extracted initializer** (probe 2026-08-26: `Minip.initializer`, `Minip.initializer.ext`, `Minip.Init` exist; `Minip.initializer.extracted` does not), so the CLI cannot obtain the initial state the way T5.3 said — Veil's `Extract.specializeAndExtractInitializer` produces `Minip.initializer.ext.extracted`, and `#gen_tester` will call it (T5.0). And rulings R24 (bind every state field), R27 (internal-mode `exec`), R32 (bind the theory once per session) changed the runtime contract the loop consumes.

Finally, nothing is pushed: `feat/spike` and `fix/minip-baseline` exist only on this machine while PANTHER commits already record their SHAs. Step 0 pushes both (user-approved).

## 2. State audit (2026-08-26)

| Item | State |
|---|---|
| M0 T0.1–T0.5 | done; `panther plugins list` shows `panther_veil`; `tests/unit/test_plugins/test_services/test_panther_veil_config.py` |
| M0 T0.6 Ivy baseline | repaired (3 commits on `$IVY` `fix/minip-baseline`), **validation run never completed** (PANTHER-side bugs) |
| M1–M4b | done; `Panther/Nct/{Types,Smt/Session,Sampler,Oracle,Trace,Enumerate,Serdes,Instances,Elab/GenTester}.lean`, `Panther/Protocols/Minip/{Spec,Serdes,Shim}.lean` |
| M5 | not started; `lakefile.lean:220-221` already roots `lean_exe panther_veil_minip` at `Panther.Protocols.Minip.Main`, which does not exist |
| M6 | Python bodies are stubs (`panther_veil.py:141-205`); `Dockerfile` is upstream Veil's |
| M7 | not started; `$FORK/scripts/` holds only Veil's profiling scripts |
| Hygiene | 82 checkbox ticks uncommitted in the 08-21 plan; fork has untracked `__pycache__/`; `$PANTHER/.claude/settings.json` untracked (enables the `lean4` plugin — leave it untracked, session-local); `panther_ivy` pointer drift (`83f2e591` recorded vs `af93acea` checked out) is intentional until the branch is merged |

## 3. Decisions taken in this plan (continuing D1–D17)

| # | Decision | Rationale |
|---|---|---|
| D18 | `NctModule` gains `init : ρ → Option σ`, emitted by `#gen_tester` from `Veil.Extract.specializeAndExtractInitializer` (`M.initializer.ext.extracted`) | Diary entry #6/#8: the type default is *not* `after_init`'s state (`ping_data` would be 0); never hand-copy the initial state |
| D19 | Receiver = one dedicated thread (`IO.asTask (prio := .dedicated)`) blocking in `UDP.Socket.recv`, timestamping and pushing `Datagram`s into a `Std.CloseableChannel`; the main loop selects `ch.recvSelector` vs `Selector.sleep 5`; stop = flag + a self-addressed wake-up datagram | AR-12 (no `recvSelector`+`Sleep` mix on the socket); no dependence on how `Async.toIO` schedules |
| D20 | `done += 1` per generated event and per processed datagram; one `tester.log` line per replayed label (a pong datagram logs three `<` lines) | I1 parity for iteration counts; the harness counts lines and datagrams separately (T7.1) |
| D21 | `metrics.json` = `{wall_ms, iterations, events_gen, events_recv, per_action:[{action, samples, disabled, relaxations, queries, sat, unsat, unknown, total_query_ms, max_query_ms}]}` | Gate 1 needs solver calls/s, per-query latency and relax counts (§4.4) |
| D22 | Tester bugs never escape as exceptions: `Loop.run` returns `testerBug`, `main` catches everything else, writes best-effort artifacts, exits 2 | An uncaught `IO` error exits 1 = "IUT violation" (§4.3 forbids that confusion) |
| D23 | The tester binds `--client` (its container IP, `$(resolve_hostname <self> dotted):4997`) so `client_ep` equals the packets' source; `--server` = `$(resolve_hostname ping_pong_server dotted):4443` — the same shell substitution PANTHER's own resolver emits | `require src = client_ep` on generated packets; PANTHER resolves names only in-container |
| D24 | minip IUT repair: drop the non-existent `set_output_redirection` call and the broken structured template path, render the plain `<role>_command.jinja`; bind `0.0.0.0`; delete `Dockerfile.buildkit` so the builder falls back to the compiling `Dockerfile`; add `IDLE_TIMEOUT` separate from `TIMEOUT` | Evidence in T6.0; the plain template is what picoquic uses (`picoquic.py:447-475`) |
| D25 | The `panther_veil` experiment runs native `linux/arm64`; the Ivy baseline stays `linux/amd64` (z3 wheel); the memo lists the asymmetry | Emulated Lean/Mathlib builds take hours; prerequisite check in T6.2 Step 1 |
| D26 | Ivy plugin gains `seed` (per-run) and `stdout_timestamps` (in-container `$EPOCHREALTIME` line stamping) on `fix/minip-baseline` | AR-15: Ivy prints no timestamps; `docker logs -t` sees only the entrypoint; containers are removed at teardown |
| D27 | Pre-registration amendment, **needs the user's dated sign-off before T7.2**: Ivy's expected class for m2b/m3 changes from `crash` to `bad_packet_dropped` | `network_implementation.ivy:358` catches `deser_err`, prints `BAD PACKET RECEIVED` to stderr and returns; no exit |
| D28 | m4 (`double_pong`) joins m5 in the 5-seed group; loopback tests use 40 iterations | Both testers detect the second pong only if the idle branch is drawn before the next ping (≈5/6 per exchange); 40 iterations ≈ 10 exchanges make a miss ≈ 10⁻⁷ |

Open for the user (defaults apply if unanswered): D25 platform; D27 amendment (must be explicit); Gate-4 line counter (`brew install cloc` vs the in-script counter in T7.1).

## 4. File structure

| Path | Responsibility |
|---|---|
| `$FORK/Panther/Nct/Types.lean` (modify) | `NctModule.init` |
| `$FORK/Panther/Nct/Elab/GenTester.lean` (modify) | `extractInitializer`, emit `init` |
| `$FORK/Panther/Nct/Bind.lean` (create) | `bindTheory`/`bindState` over any `NctModule` (moved out of `PantherTest/MinipTemplates.lean`) |
| `$FORK/Panther/Nct/Scheduler.lean` (create) | Ivy weighted draw |
| `$FORK/Panther/Nct/Runtime/Udp.lean` (create) | `Datagram`, `Conn` — the only `Std.Internal.IO.Async` user |
| `$FORK/Panther/Nct/Runtime/Loop.lean` (create) | `Config`, `Outcome`, `Loop.run`, metrics |
| `$FORK/Panther/Protocols/Minip/Tester.lean` (create) | `Minip.Tester.run` — wiring of spec, shim, codec, runtime |
| `$FORK/Panther/Protocols/Minip/Main.lean` (create) | CLI (`main`) |
| `$FORK/PantherTest/{Init,Udp,Scheduler,FakeServer,Loopback}.lean` (create) | tests |
| `$FORK/panther_veil.py`, `config_schema.py`, `version_configs/minip/v0.yaml`, `Dockerfile`, `.dockerignore`, `.gitignore` (modify) | plugin glue + image |
| `$FORK/scripts/measure/{run_matrix,parse_outputs,report,gen_scaling}.py`, `scripts/measure/tests/` (create) | harness |
| `$PP/ping_pong.py`, `version_configs/*.yaml`, `src/{fail,flaky}/miniP_server.c` (modify), `src/<variant>/` (create), `Dockerfile.buildkit`, `templates/*_structured.jinja` (delete) | IUT repair + variants |
| `$PANTHER/panther/plugins/protocols/client_server/minip/minip.py:20` (modify) | variant registry |
| `$PANTHER/tests/unit/test_plugins/test_services/{test_ping_pong_config,test_panther_veil_manager}.py` (modify/create) | PANTHER-side tests |
| `$PANTHER/experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml` (create) | experiment |
| `$IVY/config_schema.py`, `ivy_command_mixin.py`, `panther_ivy.py` (modify) | D26 |
| `$PANTHER/docs/superpowers/specs/<date>-nct-lean4-spike-memo.md` (create) | memo |

---

## 5. Step 0 — Housekeeping (before any task)

- [ ] **0.1 Push the two unpushed branches (user runs or approves; visible externally)**
  ```bash
  git -C $FORK push -u origin feat/spike
  git -C $IVY push -u origin fix/minip-baseline
  git -C $FORK status -sb | head -1   # expect: ## feat/spike...origin/feat/spike
  ```
- [ ] **0.2 Fork hygiene** — `printf '__pycache__/\n*.pyc\n' >> $FORK/.gitignore`; `cd $FORK && git add .gitignore && git commit -m "chore: ignore Python bytecode"`.
- [ ] **0.3 Plan bookkeeping in PANTHER** — (a) in `docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md` §4.2 swap the two markers: the **Send** bullet ends `log \`> act(args)\`` and the **Receive replay** bullet ends `log \`< event(args)\``; (b) insert, directly under the `### Task T5.1: UDP runtime wrapper` heading, the line `> **Superseded (2026-08-26):** T5.1–T7.3 are re-planned in \`docs/superpowers/plans/2026-08-26-nct-lean4-spike-m5-m7.md\`; the tasks below are kept for the record.`; (c) copy this plan: `cp ~/.claude/plans/about-what-need-to-ethereal-reddy.md $PANTHER/docs/superpowers/plans/2026-08-26-nct-lean4-spike-m5-m7.md && cp $PANTHER/docs/superpowers/plans/2026-08-26-nct-lean4-spike-m5-m7.md $FORK/docs/panther/plan-m5-m7.md`; (d) `cd $PANTHER && git add -f docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md docs/superpowers/plans/2026-08-26-nct-lean4-spike-m5-m7.md && git commit -m "docs: tick M0–M4b tasks, fix §4.2 markers, add the M5–M7 plan"`; `cd $FORK && git add docs/panther/plan-m5-m7.md && git commit -m "docs: M5–M7 plan copy"`. Tick checkboxes in the PANTHER copy as tasks complete.
- [ ] **0.4 Baseline checks** — `cd $FORK && lake build -R -KskipWidget=1 Panther PantherTest` (green, ≈ minutes); `cd $PANTHER && source .venv/bin/activate && pytest tests/unit/test_plugins/test_services -q --no-cov -k "veil or ping_pong"` (green). Record both outputs in the first report.

---

## 6. Milestone M5 — Runtime, CLI, loopback (gate: loopback verdict table green, `panther_veil_minip --help` exits 0)

### Task T5.0: `#gen_tester` emits the executable initializer

**Files:**
- Modify: `$FORK/Panther/Nct/Types.lean:45-56` (`NctModule`)
- Modify: `$FORK/Panther/Nct/Elab/GenTester.lean:241-247` (add `extractInitializer`), `:268` (call it), `:365-376` (emit `init`)
- Create: `$FORK/PantherTest/Init.lean`; modify `$FORK/PantherTest.lean` (import)

**Interfaces:**
- Produces: `NctModule.init : ρ → Option σ` — the post-`after_init` state under a theory, `none` if the initializer has no successful outcome. Consumed by T5.2 (`Loop.run`).

- [ ] **Step 1: Write the failing test** — `$FORK/PantherTest/Init.lean`:
```lean
import PantherTest.Toy
import PantherTest.MinipTemplates

/-!
`NctModule.init` runs the module's own `after_init` (D18); it must agree with the hand-written
`initState` the M4b tests use, field for field, and with `Toy`'s `x := false`.
-/

/-- info: toy-init some false; minip-init-matches true -/
#guard_msgs in
#eval show IO Unit from do
  let toy := (Toy.nctModule.init {}).map (·.x)
  let th := PantherTest.MinipTemplates.th
  let minip := Minip.nctModule.init th
  let matches := minip.map fun s =>
    (Minip.nctModule.stateJson s).compress ==
      (Minip.nctModule.stateJson PantherTest.MinipTemplates.initState).compress
  IO.println s!"toy-init {repr toy}; minip-init-matches {matches.getD false}"
```
Add `import PantherTest.Init` at the end of `$FORK/PantherTest.lean`.

- [ ] **Step 2: Build to see it fail** — `cd $FORK && lake build -R -KskipWidget=1 PantherTest`. Expected: `unknown constant` / field `init` errors at `PantherTest/Init.lean`.

- [ ] **Step 3: Add the field** — in `Types.lean`, after `templates : Array ActionTemplate`:
```lean
  /-- The state `after_init` leaves under a theory, or `none` if the initializer has no successful
  outcome. Emitted from Veil's own extracted initializer (`M.initializer.ext.extracted`), never
  hand-copied: the type default zeroes every field and is not the initial state (diary #6). -/
  init : ρ → Option σ
```

- [ ] **Step 4: Extract and emit** — in `GenTester.lean`, after `extractInternalMode`:
```lean
/-- The name Veil gives the extracted initializer: `M.initializer.ext.extracted`
(`Veil/Frontend/DSL/Action/Extract.lean`, `specializeAndExtractInitializer`). -/
def extractedInitializerName : Name :=
  Veil.toExtractedName (Veil.toExtName Veil.initializerName)

/-- Extracts `after_init` through Veil's own initializer extraction (external mode, as
`#model_check` does; `after_init` carries no `require`), skipping it if already present. -/
def extractInitializer (mod : Veil.Module) : CommandElabM Unit := do
  unless (← getEnv).contains (mod.name ++ extractedInitializerName) do
    Veil.Extract.specializeAndExtractInitializer (injectedBinders := #[])
      (extraDsimpsForSpecialize := #[]) (κ := mkIdent ``Std.Format) (useWeak := false) mod
```
In `elabGenTester`, right after `extractInternalMode mod`, add `extractInitializer mod`. In the `nctModule` emission add, after `templates := #[$templates,*]`:
```lean
      init := fun th =>
        (Veil.Extract.extractValidStates ($(mkIdent extractedInitializerName) $theoryT $stateT) th
          default).findSome? id
```
(`extractValidStates : VeilMultiExecM … → ρ → σ → List (Option σ)`, `Extract.lean:394`; `default` is the module-scoped `Inhabited (State FieldConcreteType)`, in scope because `#gen_tester` runs inside the module block — diary #6.) If the elaborator reports that `specializeAndExtractInitializer` does not accept those named arguments, read `Extract.lean:246-248` (its `variable` binders) and pass them positionally in that order — do not change Veil.

- [ ] **Step 5: Build and run the test** — `lake build -R -KskipWidget=1 Panther PantherTest`. Expected: success; `#guard_msgs` holds. If `init` returns `none` on Minip, run `#eval (Veil.Extract.extractAllOutcomes (Minip.initializer.ext.extracted Minip.Theory (Minip.State Minip.FieldConcreteType)) PantherTest.MinipTemplates.th default).length` via `lake env lean` and record the outcome list in the diary before changing anything.

- [ ] **Step 6: Diary + commit** — add diary entry #21 (`after_init` → `NctModule.init` via `specializeAndExtractInitializer`; why not the type default). `cd $FORK && git add Panther/Nct/Types.lean Panther/Nct/Elab/GenTester.lean PantherTest/Init.lean PantherTest.lean docs/panther/port-diary.md && git commit -m "feat(nct): #gen_tester emits the executable initializer as NctModule.init"`. PANTHER: `cd $PANTHER && git add panther/plugins/services/testers/panther_veil && git commit -m "chore(submodule): bump panther_veil (NctModule.init)"`.

### Task T5.1: UDP runtime wrapper

**Files:**
- Create: `$FORK/Panther/Nct/Runtime/Udp.lean`; `$FORK/PantherTest/Udp.lean`
- Modify: `$FORK/Panther.lean`, `$FORK/PantherTest.lean` (imports)

**Interfaces (verified at v4.28.0, `~/.elan/toolchains/leanprover--lean4---v4.28.0/src/lean/Std/`):**
- `Std.Internal.IO.Async.UDP.Socket.{mk : IO Socket, bind : Socket → SocketAddress → IO Unit, send : Socket → ByteArray → Option SocketAddress → Async Unit, recv : Socket → UInt64 → Async (ByteArray × Option SocketAddress), getSockName : Socket → IO SocketAddress}` (`Internal/Async/UDP.lean:43-135`); `Async.block : Async α → IO α` (`Basic.lean:866`); `Std.CloseableChannel.{new, recvSelector : … → Selector (Option α), sync}`, `CloseableChannel.Sync.{send : EIO Error Unit, close}` (`Sync/Channel.lean:663-791`); `Selectable.case (selector : Selector β) (cont : β → Async α)` (constructor, `Select.lean:91-104`), `Selectable.one : Array (Selectable α) → Async α` (`:125`); `Selector.sleep : Millisecond.Offset → Async (Selector Unit)` (`Timer.lean:109`, numerals via `OfNat Offset`); `Std.Net.{SocketAddress.v4, SocketAddressV4 {addr, port : UInt16}, IPv4Addr.ofParts, IPv4Addr.octets : Vector UInt8 4}` (`Net/Addr.lean:40-88`); `IO.monoMsNow : BaseIO Nat`; `IO.asTask : IO α → (prio) → BaseIO (Task (Except IO.Error α))`.
- Produces: `Panther.Nct.Runtime.Datagram {bytes, src : SocketAddressV4, tMs : Nat}`; `Conn {sock, local : SocketAddressV4, peer : Option SocketAddressV4, t0, stopping}`; `Conn.open (bind : SocketAddressV4) (peer : Option SocketAddressV4 := none) : IO Conn`; `Conn.nowMs : Conn → IO Nat`; `Conn.sendTo : Conn → SocketAddressV4 → ByteArray → IO Unit`; `Conn.send : Conn → ByteArray → IO Unit` (to `peer`); `Conn.startReceiver : Conn → Std.CloseableChannel Datagram → IO (Task (Except IO.Error Unit))`; `Conn.stop : Conn → IO Unit`.

- [ ] **Step 1: Write the failing test** — `$FORK/PantherTest/Udp.lean`:
```lean
import Panther.Nct.Runtime.Udp

open Panther.Nct.Runtime Std.Internal.IO.Async Std.Net

namespace PantherTest.Udp

def loopback (port : UInt16 := 0) : SocketAddressV4 := { addr := IPv4Addr.ofParts 127 0 0 1, port }

end PantherTest.Udp

open PantherTest.Udp

/-- info: received 14 from-sender true within-200ms true stopped true -/
#guard_msgs in
#eval show IO Unit from do
  let a ← Conn.open (loopback 0)
  let b ← Conn.open (loopback 0) (some a.local)
  let ch ← Std.CloseableChannel.new (α := Datagram)
  let receiver ← a.startReceiver ch
  b.send (ByteArray.mk (Array.replicate 14 0x2a))
  let got ← (show Async (Option (Option Datagram)) from do
    let sleep ← Selector.sleep 200
    Selectable.one #[
      Selectable.case ch.recvSelector (fun d => pure (some d)),
      Selectable.case sleep (fun _ => pure none)]).block
  a.stop
  IO.sleep 50
  let stopped ← IO.hasFinished receiver
  match got with
  | some (some d) =>
    IO.println s!"received {d.bytes.size} from-sender {d.src.port == b.local.port} \
      within-200ms {d.tMs < 200} stopped {stopped}"
  | some none => IO.println "channel closed early"
  | none => IO.println "received nothing in 200 ms"
```
Add `import PantherTest.Udp` to `PantherTest.lean` and `import Panther.Nct.Runtime.Udp` to `Panther.lean`.

- [ ] **Step 2: Build to see it fail** — `lake build -R -KskipWidget=1 PantherTest`. Expected: unknown module `Panther.Nct.Runtime.Udp`.

- [ ] **Step 3: Implement** — `$FORK/Panther/Nct/Runtime/Udp.lean`:
```lean
import Std.Internal.Async.UDP
import Std.Internal.Async.Select
import Std.Internal.Async.Timer
import Std.Sync.Channel

/-!
# UDP runtime wrapper
The only module that touches `Std.Internal.IO.Async` (D9). One socket per tester; the receiver runs
on a dedicated thread and hands timestamped datagrams to the main loop through a
`Std.CloseableChannel` (AR-12, D19). Clock: milliseconds since `Conn.open` (diary #20).
-/

namespace Panther.Nct.Runtime

open Std.Internal.IO.Async
open Std.Net

/-- One datagram as the receiver hands it to the main loop. -/
structure Datagram where
  bytes : ByteArray
  src : SocketAddressV4
  /-- Milliseconds since `Conn.open`, read on arrival. -/
  tMs : Nat

/-- A bound UDP socket, its run-relative clock and its stop flag. -/
structure Conn where
  sock : UDP.Socket
  local : SocketAddressV4
  peer : Option SocketAddressV4
  t0 : Nat
  stopping : IO.Ref Bool

private def v4! : SocketAddress → IO SocketAddressV4
  | .v4 a => pure a
  | .v6 _ => throw <| IO.userError "IPv6 socket address; the tester is IPv4-only"

/-- Binds `bind` (port 0 = ephemeral; `local` reports the actual port). -/
def Conn.open (bind : SocketAddressV4) (peer : Option SocketAddressV4 := none) : IO Conn := do
  let sock ← UDP.Socket.mk
  sock.bind (.v4 bind)
  let local ← v4! (← sock.getSockName)
  return { sock, local, peer, t0 := ← IO.monoMsNow, stopping := ← IO.mkRef false }

def Conn.nowMs (c : Conn) : IO Nat := return (← IO.monoMsNow) - c.t0

def Conn.sendTo (c : Conn) (to : SocketAddressV4) (b : ByteArray) : IO Unit :=
  (c.sock.send b (some (.v4 to))).block

def Conn.send (c : Conn) (b : ByteArray) : IO Unit := do
  let some peer := c.peer | throw <| IO.userError "Conn.send: no peer configured"
  c.sendTo peer b

/-- Where a self-addressed wake-up goes: the bound address, or loopback when bound to `0.0.0.0`. -/
def Conn.selfAddr (c : Conn) : SocketAddressV4 :=
  if c.local.addr.octets.toArray == #[0, 0, 0, 0] then
    { c.local with addr := IPv4Addr.ofParts 127 0 0 1 }
  else c.local

/-- Spawns the receiver on a dedicated thread: blocks in `recv`, timestamps each datagram and pushes
it into `ch`; returns after `stop` (the wake-up datagram is dropped), closing `ch` on the way out so
the consumer sees `none`. Errors close the channel too. -/
def Conn.startReceiver (c : Conn) (ch : Std.CloseableChannel Datagram) :
    IO (Task (Except IO.Error Unit)) := do
  let push (d : Datagram) : IO Unit :=
    EIO.toIO (fun _ => IO.userError "receiver: channel closed") (ch.sync.send d)
  let close : IO Unit := EIO.toIO (fun _ => IO.userError "receiver: close failed") ch.sync.close
  let loop : IO Unit := do
    repeat
      let (bytes, from?) ← (c.sock.recv 2048).block
      if ← c.stopping.get then break
      let tMs ← c.nowMs
      match from? with
      | some (.v4 src) => push { bytes, src, tMs }
      | _ => pure ()
  IO.asTask (prio := .dedicated) (do try loop finally close)

/-- Sets the stop flag and wakes the receiver with a one-byte self-addressed datagram. -/
def Conn.stop (c : Conn) : IO Unit := do
  c.stopping.set true
  c.sendTo c.selfAddr (ByteArray.mk #[0])

end Panther.Nct.Runtime
```
If `EIO.toIO` does not accept the channel's error type this way, use `(ch.sync.send d).toIO (fun e => IO.userError (toString e))` after checking the error type with `lean_hover_info` on `Std.CloseableChannel.Sync.send`.

- [ ] **Step 4: Build and run the test** — `lake build -R -KskipWidget=1 Panther PantherTest`. Expected: `#guard_msgs` holds. If `stopped` is `false`, the wake-up datagram did not reach the socket: print `c.selfAddr` and check that the bound address is `127.0.0.1:<port>`; if `received nothing`, the receiver thread never ran — switch `IO.asTask` to `(loop).toIO` (`Async.toIO : Async α → IO (AsyncTask α)`, `Basic.lean:859`) and record which one works in the diary (entry #22).

- [ ] **Step 5: Commit** — `git add Panther/Nct/Runtime/Udp.lean PantherTest/Udp.lean Panther.lean PantherTest.lean docs/panther/port-diary.md && git commit -m "feat(runtime): UDP connection wrapper with receiver thread and channel"`.

### Task T5.2: Scheduler, generic binding, main loop

**Files:**
- Create: `$FORK/Panther/Nct/Scheduler.lean`, `$FORK/Panther/Nct/Bind.lean`, `$FORK/Panther/Nct/Runtime/Loop.lean`, `$FORK/PantherTest/Scheduler.lean`
- Modify: `$FORK/PantherTest/MinipTemplates.lean:58-104` (replace the local `bindTheory`/`bindState` by the library ones), `$FORK/Panther.lean`, `$FORK/PantherTest.lean`

**Interfaces:**
- Consumes: `Smt.Session.{create tm smt seed queryTimeoutMs, push, pop, assert, sym!, mkEq, mkValue, getStats}`, `Sampler.sample : Session → Array ArgSpec → StdGen → IO (Option SampleResult × StdGen)`, `Oracle.runLabel : NctModule → κ → ρ → σ → Outcome σ` (`.ok st' | .violation exId st | .noSuccess`), `Trace.RunLog.{start, logGen, logRecv}`, `Trace.Verdict`, `NctModule.{templates, init, exec, mkLabel, labelName, labelArgs, readField, readTheoryField, assertionInfo, stateJson}`, `Conn`, `Datagram` (T5.1).
- Produces: `Scheduler.draw : Array Float → StdGen → Option Nat × StdGen`; `Bind.bindTheory : Session → ActionTemplate → NctModule ρ σ κ → ρ → IO Unit`; `Bind.bindState : Session → ActionTemplate → NctModule ρ σ κ → σ → Bool → Nat → IO Unit`; `Runtime.Config {seed, iterations, timeoutMs, queryTimeoutMs := 0, echo := false}`; `Runtime.Outcome σ {verdict, log, iterationsDone, metrics : Json, finalState : Option σ}`; `Loop.run (M : NctModule ρ σ κ) (th : ρ) (conn : Conn) (ch : CloseableChannel Datagram) (outgoing : κ → Option ByteArray) (replay : BitVec 64 → SocketAddressV4 → ByteArray → Except String (List κ)) (cfg : Config) : IO (Outcome σ)`.

- [ ] **Step 1: Scheduler test** — `$FORK/PantherTest/Scheduler.lean`:
```lean
import Panther.Nct.Scheduler

open Panther.Nct

/-- info: idle-in-band true actions-in-band true -/
#guard_msgs in
#eval show IO Unit from do
  let mut gen := mkStdGen 7
  let mut counts : Array Nat := #[0, 0, 0, 0, 0]   -- index 4 = idle branch
  for _ in [0:10000] do
    let (d, g) := Scheduler.draw #[1, 1, 1, 1] gen
    gen := g
    let k := d.getD 4
    counts := counts.set! k (counts[k]! + 1)
  let freq (k : Nat) : Float := counts[k]!.toFloat / 10000.0
  let idleOk := (freq 4 - 5.0 / 9.0).abs < 0.02
  let actionsOk := (List.range 4).all fun k => (freq k - 1.0 / 9.0).abs < 0.02
  IO.println s!"idle-in-band {idleOk} actions-in-band {actionsOk}"
```

- [ ] **Step 2: Scheduler** — `$FORK/Panther/Nct/Scheduler.lean`:
```lean
namespace Panther.Nct.Scheduler

/-- Ivy's constant weight for the wait branch (`ivy_to_cpp.py:7828-7900`). -/
def idleWeight : Float := 5.0

/-- One Ivy draw: `r ∈ [0, Σ weights + idleWeight)`; `some i` picks action `i` by cumulative
weight, `none` is the wait branch. A disabled action is the caller's business — it redraws. -/
def draw (weights : Array Float) (gen : StdGen) : Option Nat × StdGen :=
  let total := weights.foldl (· + ·) 0.0 + idleWeight
  let (n, gen) := randNat gen 0 999999
  let r := n.toFloat / 1000000.0 * total
  let pick := Id.run do
    let mut acc := 0.0
    for i in [0:weights.size] do
      acc := acc + weights[i]!
      if r < acc then return some i
    return none
  (pick, gen)

end Panther.Nct.Scheduler
```
Build: `lake build -R -KskipWidget=1 Panther PantherTest` (after adding the imports). Expected: the guard holds.

- [ ] **Step 3: Generic binding** — `$FORK/Panther/Nct/Bind.lean` (bodies moved verbatim from `PantherTest/MinipTemplates.lean:74-104`, generalised over `NctModule`):
```lean
import Panther.Nct.Smt.Session

namespace Panther.Nct.Bind

/-- Pins every theory symbol of `t` to its value under `th` at the solver's base scope — once per
session, the theory being constant for a run (ruling R32). -/
def bindTheory (s : Smt.Session) (t : ActionTemplate) (M : NctModule ρ σ κ) (th : ρ) : IO Unit := do
  for (sym, field, _) in t.theorySyms do
    let some v := M.readTheoryField th field
      | throw <| IO.userError s!"readTheoryField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))

/-- Pins every pre-state symbol of `t` to its value in `st` (ruling R24: all fields), plus
`generating` and `now_ms`. The caller scopes it with `push`/`pop` around the sample. -/
def bindState (s : Smt.Session) (t : ActionTemplate) (M : NctModule ρ σ κ) (st : σ)
    (generating : Bool) (nowMs : Nat) : IO Unit := do
  for (sym, field, _) in t.stateSyms do
    let some v := M.readField st field
      | throw <| IO.userError s!"readField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))
  s.assert (← s.mkEq (← s.sym! t.generatingSym) (← s.mkValue (.bool generating)))
  s.assert (← s.mkEq (← s.sym! t.nowSym) (← s.mkValue (.bv 64 nowMs)))

end Panther.Nct.Bind
```
In `PantherTest/MinipTemplates.lean` add `import Panther.Nct.Bind`, delete the local `bindTheory`/`bindState` (lines 58-104) and call `Bind.bindTheory s t Minip.nctModule th` / `Bind.bindState s t Minip.nctModule st generating now` in `drawBound`. Build; all existing guards must still hold.

- [ ] **Step 4: Main loop** — `$FORK/Panther/Nct/Runtime/Loop.lean`:
```lean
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

structure Config where
  seed : Nat
  iterations : Nat
  timeoutMs : Nat
  queryTimeoutMs : Nat := 0
  /-- Print every `tester.log` line as it is logged (container logs). -/
  echo : Bool := false

structure ActionCounters where
  samples : Nat := 0
  disabled : Nat := 0
  relaxations : Nat := 0
deriving Inhabited

structure Outcome (σ : Type) where
  verdict : Trace.Verdict
  log : Trace.RunLog
  iterationsDone : Nat
  metrics : Json
  finalState : Option σ

/-- `metrics.json` (D21). -/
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

def Loop.run (M : NctModule ρ σ κ) (th : ρ) (conn : Conn) (ch : Std.CloseableChannel Datagram)
    (outgoing : κ → Option ByteArray)
    (replay : BitVec 64 → Std.Net.SocketAddressV4 → ByteArray → Except String (List κ))
    (cfg : Config) : IO (Outcome σ) := do
  let mut log ← Trace.RunLog.start
  let some st0 := M.init th
    | return { verdict := .testerBug "initializer produced no state", log, iterationsDone := 0,
               metrics := Json.mkObj [], finalState := none }
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let mut sessions : Array Smt.Session := #[]
  for t in M.templates do
    let s ← Smt.Session.create tm t.smt cfg.seed cfg.queryTimeoutMs
    Bind.bindTheory s t M th
    sessions := sessions.push s
  let weights := M.templates.map (·.weight)
  let mut counters : Array ActionCounters := M.templates.map fun _ => {}
  let mut gen := mkStdGen cfg.seed
  let mut st := st0
  let mut done := 0
  let mut nGen := 0
  let mut nRecv := 0
  let mut verdict : Option Trace.Verdict := none
  while verdict.isNone && done < cfg.iterations do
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
          | verdict := some (.testerBug s!"mkLabel rejected {repr r.values} for `{t.action}`"); break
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
            | .violation e _ =>
              verdict := some (.specViolation ((M.assertionInfo e).getD (toString e)))
              break
            | .noSuccess =>
              verdict := some (.testerBug s!"replayed `{M.labelName l}` has no outcome")
              break
          nRecv := nRecv + 1
          done := done + 1
  let wallMs ← conn.nowMs
  let mut per : Array (String × ActionCounters × Smt.SessionStats) := #[]
  for t in M.templates, c in counters, s in sessions do
    per := per.push (t.action, c, ← s.getStats)
  return { verdict := verdict.getD .pass, log, iterationsDone := done,
           metrics := metricsJson wallMs done nGen nRecv per, finalState := some st }

end Panther.Nct.Runtime
```
Notes for the implementer: `finalize` is not executed at exit — Minip's is `pure ()` and `mkLabel` only knows listed actions (say so in the diary). `break` inside a `match` arm inside `while` is legal `do`-notation. `M.templates[i]!` needs `Inhabited ActionTemplate` (it derives it).

- [ ] **Step 5: Build; commit** — add `import Panther.Nct.Scheduler`, `import Panther.Nct.Bind`, `import Panther.Nct.Runtime.Loop` to `Panther.lean`, `import PantherTest.Scheduler` to `PantherTest.lean`; `lake build -R -KskipWidget=1 Panther PantherTest`. Expected: success, all guards hold (no loop test yet — T5.4 covers it end to end). `git add Panther/Nct/Scheduler.lean Panther/Nct/Bind.lean Panther/Nct/Runtime/Loop.lean PantherTest/Scheduler.lean PantherTest/MinipTemplates.lean Panther.lean PantherTest.lean && git commit -m "feat(runtime): Ivy-parity weighted scheduler, generic binding, main loop with metrics"`.

### Task T5.3: Minip tester wiring and CLI

**Files:**
- Create: `$FORK/Panther/Protocols/Minip/Tester.lean`, `$FORK/Panther/Protocols/Minip/Main.lean`
- Modify: `$FORK/Panther.lean`, `$FORK/.github/workflows/panther.yml:23` (add `panther_veil_minip`)

**Interfaces:**
- Consumes: `Minip.Theory.mk : BitVec 48 → BitVec 48 → BitVec 32 → BitVec 16 → Theory` (fields `client_ep server_ep ping_word request_len`), `Minip.nctModule`, `Minip.Wire.{encode, decode}`, `Minip.Shim.{epOfSocket, outgoing, replayLabels}`, `Loop.run`, `Conn`.
- Produces: `Minip.Tester.run (client server : SocketAddressV4) (cfg : Runtime.Config) : IO (Runtime.Outcome (Minip.State Minip.FieldConcreteType))` — binds `client`, starts the receiver, runs the loop, stops the receiver; `main : List String → IO UInt32`.

- [ ] **Step 1: Tester wiring** — `$FORK/Panther/Protocols/Minip/Tester.lean`:
```lean
import Panther.Nct.Runtime.Loop
import Panther.Protocols.Minip.Shim

namespace Minip.Tester

open Panther.Nct Panther.Nct.Runtime Std.Net

/-- The theory for one run: the endpoints as bound/configured, the ASCII word `ping`, a four-byte
request (diary #10, #14). -/
def theoryFor (client server : SocketAddressV4) : Minip.Theory :=
  { client_ep := Shim.epOfSocket client, server_ep := Shim.epOfSocket server,
    ping_word := 0x70696e67, request_len := 4 }

def replayFor (clientEp : BitVec 48) (now : BitVec 64) (src : SocketAddressV4) (bytes : ByteArray) :
    Except String (List Minip.Label) :=
  (Minip.Wire.decode bytes).map (Shim.replayLabels now (Shim.epOfSocket src) clientEp)

def outgoing (l : Minip.Label) : Option ByteArray := (Shim.outgoing l).map Minip.Wire.encode

/-- Binds `client`, runs the tester against `server`, stops the receiver. The theory's `client_ep`
is the address actually bound (`Conn.local`), so an ephemeral port works. -/
def run (client server : SocketAddressV4) (cfg : Config) :
    IO (Outcome (Minip.State Minip.FieldConcreteType)) := do
  let conn ← Conn.open client (some server)
  let th := theoryFor conn.local server
  let ch ← Std.CloseableChannel.new
  let _ ← conn.startReceiver ch
  try
    Loop.run Minip.nctModule th conn ch outgoing (replayFor th.client_ep) cfg
  finally
    conn.stop

end Minip.Tester
```

- [ ] **Step 2: CLI** — `$FORK/Panther/Protocols/Minip/Main.lean`:
```lean
import Panther.Protocols.Minip.Tester

open Panther.Nct Panther.Nct.Runtime Std.Net

namespace Minip.Cli

structure Args where
  server : SocketAddressV4
  client : SocketAddressV4
  seed : Nat := 0
  iterations : Nat := 100
  timeoutMs : Nat := 120000
  logDir : System.FilePath := "."
  queryTimeoutMs : Nat := 0
  echo : Bool := true

def usage : String :=
  "usage: panther_veil_minip --server A.B.C.D:PORT --client A.B.C.D:PORT [--seed N] \
   [--iterations N] [--timeout-ms N] [--log-dir PATH] [--query-timeout-ms N] [--quiet]"

def parseAddr (s : String) : Except String SocketAddressV4 := do
  let [host, port] := s.splitOn ":" | throw s!"expected A.B.C.D:PORT, got `{s}`"
  let octets := (host.splitOn ".").map String.toNat?
  let [some a, some b, some c, some d] := octets | throw s!"bad IPv4 address `{host}`"
  if a > 255 || b > 255 || c > 255 || d > 255 then throw s!"octet out of range in `{host}`"
  let some p := port.toNat? | throw s!"bad port `{port}`"
  if p > 65535 then throw s!"port out of range `{port}`"
  return { addr := IPv4Addr.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8, port := p.toUInt16 }

def parseArgs (args : List String) : Except String Args := do
  let mut server : Option SocketAddressV4 := none
  let mut client : Option SocketAddressV4 := none
  let mut seed := 0; let mut iterations := 100; let mut timeoutMs := 120000
  let mut logDir : System.FilePath := "."; let mut queryTimeoutMs := 0; let mut echo := true
  let mut rest := args
  repeat
    match rest with
    | [] => break
    | "--quiet" :: r => echo := false; rest := r
    | flag :: v :: r =>
      match flag with
      | "--server" => server := some (← parseAddr v)
      | "--client" => client := some (← parseAddr v)
      | "--seed" => seed ← nat flag v
      | "--iterations" => iterations ← nat flag v
      | "--timeout-ms" => timeoutMs ← nat flag v
      | "--query-timeout-ms" => queryTimeoutMs ← nat flag v
      | "--log-dir" => logDir := v
      | _ => throw s!"unknown option `{flag}`"
      rest := r
    | [flag] => throw s!"option `{flag}` needs a value"
  let some server := server | throw "--server is required"
  let some client := client | throw "--client is required"
  return { server, client, seed, iterations, timeoutMs, logDir, queryTimeoutMs, echo }
where
  nat (flag v : String) : Except String Nat :=
    match v.toNat? with | some n => .ok n | none => .error s!"`{flag}` expects a number, got `{v}`"

def run (a : Args) : IO UInt32 := do
  let out ← Minip.Tester.run a.client a.server
    { seed := a.seed, iterations := a.iterations, timeoutMs := a.timeoutMs,
      queryTimeoutMs := a.queryTimeoutMs, echo := a.echo }
  out.log.writeArtifacts a.logDir a.seed out.iterationsDone out.verdict out.metrics
  IO.println s!"verdict {out.verdict.tag} {out.verdict.reason} iterations {out.iterationsDone}"
  return out.verdict.exitCode

end Minip.Cli

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then IO.println Minip.Cli.usage; return 0
  match Minip.Cli.parseArgs args with
  | .error e => IO.eprintln s!"{e}\n{Minip.Cli.usage}"; return 2
  | .ok a =>
    try Minip.Cli.run a
    catch e =>
      IO.eprintln s!"tester bug: {e}"
      let log ← Panther.Nct.Trace.RunLog.start
      try log.writeArtifacts a.logDir a.seed 0 (.testerBug (toString e)) (Lean.Json.mkObj [])
      catch _ => pure ()
      return 2
```
(`main` must be top-level in the `lean_exe` root module.)

- [ ] **Step 3: Build the executable** — add `import Panther.Protocols.Minip.Tester` to `Panther.lean` (not `Main`); `lake build -R -KskipWidget=1 Panther panther_veil_minip && .lake/build/bin/panther_veil_minip --help; echo "exit=$?"`. Expected: usage line, `exit=0`; `.lake/build/bin/panther_veil_minip --server 127.0.0.1:1 ; echo $?` → the `--client is required` message and `2`.

- [ ] **Step 4: CI + commit** — in `.github/workflows/panther.yml` change the last line to `- run: lake build -R -KskipWidget=1 Panther PantherTest panther_veil_minip` and delete the "Add `panther_veil_minip` …" comment. `git add Panther/Protocols/Minip/Tester.lean Panther/Protocols/Minip/Main.lean Panther.lean .github/workflows/panther.yml && git commit -m "feat(minip): tester wiring and panther_veil_minip CLI"`.

### Task T5.4: Fake minip server and the loopback verdict table (M5 gate)

**Files:**
- Create: `$FORK/PantherTest/FakeServer.lean`, `$FORK/PantherTest/Loopback.lean`; modify `$FORK/PantherTest.lean`

**Interfaces:**
- Produces: `PantherTest.FakeServer.Behaviour := functional (delayMs : Nat) | pongAsPing | truncated13 | noTimestamp5 | doublePong | unsolicitedAfterFirst | garbageByte`; `FakeServer.start : Behaviour → IO Server`; `Server.addr : SocketAddressV4`; `Server.stop : IO Unit`.

- [ ] **Step 1: Fake server** — `$FORK/PantherTest/FakeServer.lean`:
```lean
import Panther.Nct.Runtime.Udp
import Panther.Protocols.Minip.Serdes

/-!
A minip server on loopback whose misbehaviour is chosen per test (plan §4.4 gate 3, m1–m8 in
process). It answers every well-formed ping; the stop flag plus a self-addressed datagram end its
receive loop the way `Conn.stop` ends the tester's.
-/

namespace PantherTest.FakeServer

open Panther.Nct.Runtime Std.Internal.IO.Async Std.Net

inductive Behaviour where
  | functional (delayMs : Nat)
  | pongAsPing
  | truncated13
  | noTimestamp5
  | doublePong
  | unsolicitedAfterFirst
  | garbageByte

def pong (w : Minip.Wire) (nowMs : Nat) : Minip.Wire :=
  { tag := Minip.Wire.pongTag, data := w.data, ts := BitVec.ofNat 64 nowMs }

/-- The datagrams sent back for one ping, in order, each after its delay (ms). -/
def replies (b : Behaviour) (w : Minip.Wire) (nowMs : Nat) (first : Bool) :
    List (Nat × ByteArray) :=
  let p := (pong w nowMs).encode
  match b with
  | .functional d => [(d, p)]
  | .pongAsPing => [(0, { pong w nowMs with tag := Minip.Wire.pingTag }.encode)]
  | .truncated13 => [(0, p.extract 0 13)]
  | .noTimestamp5 => [(0, p.extract 0 5)]
  | .doublePong => [(0, p), (0, p)]
  | .unsolicitedAfterFirst => if first then [(0, p), (300, p)] else [(0, p)]
  | .garbageByte => [(0, { pong w nowMs with data := w.data ^^^ 0xFFFFFFFF }.encode)]

structure Server where
  conn : Conn
  task : Task (Except IO.Error Unit)

def start (b : Behaviour) : IO Server := do
  let conn ← Conn.open { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 }
  let first ← IO.mkRef true
  let loop : IO Unit := do
    repeat
      let (bytes, from?) ← (conn.sock.recv 64).block
      if ← conn.stopping.get then break
      let some (.v4 src) := from? | continue
      let .ok w := Minip.Wire.decode bytes | continue
      if w.tag != Minip.Wire.pingTag then continue
      let isFirst ← first.modifyGet fun f => (f, false)
      for (delay, reply) in replies b w (← conn.nowMs) isFirst do
        if delay > 0 then IO.sleep delay.toUInt32
        conn.sendTo src reply
  let task ← IO.asTask (prio := .dedicated) loop
  return { conn, task }

def Server.addr (s : Server) : SocketAddressV4 := s.conn.local
def Server.stop (s : Server) : IO Unit := s.conn.stop

end PantherTest.FakeServer
```

- [ ] **Step 2: Verdict table** — `$FORK/PantherTest/Loopback.lean` (expected classes = plan §4.4 gate 3; the assertion site is rendered as its procedure name only, never `line:column`, as `PantherTest/MinipTemplates.lean` does):
```lean
import PantherTest.FakeServer
import Panther.Protocols.Minip.Tester

namespace PantherTest.Loopback

open Panther.Nct Panther.Nct.Runtime Std.Net PantherTest.FakeServer

/-- Runs the tester against a fake server; renders `tag[:procedure]`. 40 iterations ≈ 10 exchanges
(D28: enough for the double-pong race to resolve); the 8 s deadline bounds the slow case. -/
def runCase (b : Behaviour) (seed : Nat := 1) : IO String := do
  let server ← start b
  let out ← try
      Minip.Tester.run { addr := IPv4Addr.ofParts 127 0 0 1, port := 0 } server.addr
        { seed, iterations := 40, timeoutMs := 8000 }
    finally server.stop
  let site := match out.verdict with
    | .specViolation a => ":" ++ (a.splitOn ":").headD "?"
    | .testerBug m => ":" ++ m
    | _ => ""
  return out.verdict.tag ++ site

end PantherTest.Loopback

open PantherTest.Loopback PantherTest.FakeServer

/--
info: functional pass
pongAsPing spec_violation:frame_ping_handle
truncated13 malformed_wire
noTimestamp5 malformed_wire
doublePong spec_violation:frame_pong_handle
unsolicitedAfterFirst spec_violation:frame_pong_handle
garbageByte pass
slow3500 spec_violation:frame_pong_handle
-/
#guard_msgs in
#eval show IO Unit from do
  let cases : List (String × Behaviour) :=
    [ ("functional", .functional 50), ("pongAsPing", .pongAsPing), ("truncated13", .truncated13)
    , ("noTimestamp5", .noTimestamp5), ("doublePong", .doublePong)
    , ("unsolicitedAfterFirst", .unsolicitedAfterFirst), ("garbageByte", .garbageByte)
    , ("slow3500", .functional 3500) ]
  for (name, b) in cases do
    IO.println s!"{name} {← runCase b}"
```
Why each class: `pongAsPing` replays through `frame_ping_handle` whose `require ¬ ping_frame_pending` fails; `truncated13`/`noTimestamp5` fail `Wire.decode`'s length check; `doublePong`/`unsolicitedAfterFirst` hit `frame_pong_handle`'s `require ping_frame_pending` on the extra pong; `garbageByte` passes because the receive path never checks pong data (control); `slow3500` fails `require current_time < 3000` (`last_bp_ms` set at the ping's generation).

- [ ] **Step 3: Build; diagnose; commit** — add both imports to `PantherTest.lean`; `lake build -R -KskipWidget=1 Panther PantherTest panther_veil_minip`. Expected: the guard holds in ≈ 5 s. If `functional` is `timeout`, the tester never received: check that `Conn.local` after binding `127.0.0.1:0` reports a real port and that the fake server's `recv 64` runs (add a temporary `IO.eprintln`). If `doublePong` is `pass`, raise iterations to 80 and record the measured miss rate in the diary (D28). Then: diary entry #23 (loopback table, timing facts, anything that differs from the plan) and `git add PantherTest/FakeServer.lean PantherTest/Loopback.lean PantherTest.lean docs/panther/port-diary.md && git commit -m "test: fake minip server behaviours and loopback verdict table"`. PANTHER: `cd $PANTHER && git add panther/plugins/services/testers/panther_veil && git commit -m "chore(submodule): bump panther_veil (M5: runtime, CLI, loopback)"`.

**M5 gate report (stop and report):** build output, the eight verdict lines, `panther_veil_minip --help`, and `metrics.json` from one manual loopback run (`.lake/build/bin/panther_veil_minip --server 127.0.0.1:<port of a fake server started from a lean snippet> …` is optional; the `#eval` table is the evidence).

---

## 7. Milestone M0 closure + M6 — IUT repair, plugin glue, image, variants, end-to-end (gate: `panther run` panther_veil vs `ping_pong` ⇒ PASS)

### Task T6.0: Repair the minip IUT plugin (unblocks the Ivy baseline and T6.4)

**Files:**
- Modify: `$PP/ping_pong.py:236-322` (`generate_deployment_commands`), `$PP/version_configs/{functional,fail,flaky,random,vulnerable}.yaml` (`source`), `$PP/src/fail/miniP_server.c:15`, `$PP/src/flaky/miniP_server.c:15`
- Delete: `$PP/Dockerfile.buildkit`, `$PP/templates/server_command_structured.jinja`, `$PP/templates/client_command_structured.jinja`
- Test: `$PANTHER/tests/unit/test_plugins/test_services/test_ping_pong_config.py`

**Evidence (verified 2026-08-26):** `ping_pong.py:295` calls `builder.set_output_redirection`, absent from `ServiceCommandBuilder` (`panther/core/command_processor/builders/service_builder.py:38`; redirection is the entrypoint's job — `entrypoint.sh.jinja:748`); the structured template starts with `#!/bin/bash` + comments that end up inside `FULL_CMD` and the renderer's Jinja env autoescapes (`template_renderer.py:68,200-208`), so even without the crash the server would get no `-i/-p` and exit with usage (`miniP_server.c:69-80`); `Dockerfile.buildkit` never `ADD`s `src/` nor compiles (`:43-58,103`) and is chosen first whenever `use_buildx: true` (`docker_builder.py:1064-1071,1593-1607`), falling back to `Dockerfile` (`:12-18`, which compiles) only when absent; `network.source: "127.0.0.1"` is unreachable from the tester container; `src/fail|flaky/miniP_server.c:15` include headers that do not exist. The server waits **indefinitely** for the first ping (`recvfrom`, no timeout) and exits only after `TIMEOUT` (3 s) without a *further* ping (`miniP_server.c:49`), so start-up ordering is not a problem; keeping pings flowing is.

- [ ] **Step 1: Tests first** — append to `test_ping_pong_config.py` (find the class name with `grep -n "^class" $PP/ping_pong.py`; the fixture shape mirrors the file's existing tests):
```python
from unittest.mock import patch

def _server_manager():
    proto = ProtocolConfig(name="minip", version="functional", role="server")
    cfg = PingPongConfig(
        name="ping_pong_server", protocol=proto,
        version=PingPongConfig.load_version(protocol_version_override="functional"),
    )
    with patch("subprocess.run"):
        return PingPongServiceManager(cfg, "iut", proto, "ping_pong")

@pytest.mark.unit
def test_server_run_command_binds_all_interfaces():
    cmd = _server_manager().generate_run_command()
    assert cmd["command_binary"] == "./miniP_server"
    assert cmd["command_args"] == "-p 4443 -i 0.0.0.0"
    assert cmd["working_dir"] == "/opt/ping-pong/"

@pytest.mark.unit
@pytest.mark.parametrize("variant", ["fail", "flaky"])
def test_variant_sources_include_delay_header(variant):
    src = Path(__file__).parents[4] / "panther/plugins/services/iut/minip/ping_pong/src" / variant / "miniP_server.c"
    assert '#include "delay.h"' in src.read_text()
```
Run: `pytest tests/unit/test_plugins/test_services/test_ping_pong_config.py -q --no-cov`. Expected: the two new tests fail (`AttributeError` / include assertion). If constructing the manager raises inside `emit_command_generation_started` with `event_manager=None`, patch that method too.

- [ ] **Step 2: Rewrite `generate_deployment_commands`** — replace the body from `# Build parameters based on role` (`:248`) to the end (`:321`) with:
```python
        role_name = (self.role.name if hasattr(self.role, "name") else str(self.role)).lower()
        version = getattr(self.service_config_to_test, "version", None) or (
            self.service_config_to_test.implementation.version
        )
        params = copy.deepcopy(version.server if role_name == "server" else version.client)
        params.setdefault("network", {}).setdefault("source", "0.0.0.0")
        params["target"] = self.service_targets or "$TARGET_IP"
        self.working_dir = params["binary"]["dir"]
        return self.render_commands(params, f"{role_name}_command.jinja").strip()
```
Add `import copy`; delete the now-unused `ServiceCommandBuilder` import. The test file needs `from pathlib import Path`, `from unittest.mock import patch` and the manager import (`from panther.plugins.services.iut.minip.ping_pong.ping_pong import <class from the grep>`). `render_commands` is `services_interface.py:265-311`, the path `picoquic.py:447-475` uses; `server_command.jinja` renders `-p {{ network.port }} -i {{ network.source }}`.

- [ ] **Step 3: Sources, yamls, dead files**
```bash
cd $PP && sed -i '' 's/source: "127.0.0.1"/source: "0.0.0.0"/' version_configs/*.yaml
sed -i '' 's/#include "delay_fail.h"/#include "delay.h"/' src/fail/miniP_server.c
sed -i '' 's/#include "delay_flaky.h"/#include "delay.h"/' src/flaky/miniP_server.c
for v in functional fail flaky; do cc -fsyntax-only -Wno-deprecated-declarations src/$v/miniP_server.c || echo "FAIL $v"; done
git rm Dockerfile.buildkit templates/server_command_structured.jinja templates/client_command_structured.jinja
```
Expected: no `FAIL`.

- [ ] **Step 4: Tests pass; commit** — `pytest tests/unit/test_plugins/test_services/test_ping_pong_config.py -q --no-cov` → all pass. `cd $PANTHER && git add panther/plugins/services/iut/minip/ping_pong/ping_pong.py panther/plugins/services/iut/minip/ping_pong/version_configs panther/plugins/services/iut/minip/ping_pong/src/fail/miniP_server.c panther/plugins/services/iut/minip/ping_pong/src/flaky/miniP_server.c tests/unit/test_plugins/test_services/test_ping_pong_config.py && git commit -m "fix(minip-iut): runnable ping_pong server (plain template, 0.0.0.0 bind, compiling image, fail/flaky include)"` (the `git rm`s are already staged).

- [ ] **Step 5 (M0 gate — user runs, sandbox off):** remove the stale binary-less image (the builder skips existing tags: `service_manager_docker_mixin.py:324-339`), then run the Ivy baseline:
```bash
docker images --format '{{.Repository}}:{{.Tag}}' | grep '^ping_pong' | xargs -r docker rmi
cd $PANTHER && panther run --config experiment-config/protocols/minip/experiment_config_panther_ivy_minip.yaml
grep -cE '^[<>] ' outputs/<date>/<id>/logs/ivy_tester/runtime/stdout.log
grep -oE '(assumption|assertion)_failed\([^)]*\)|exit code: [0-9]+' outputs/<date>/<id>/logs/ivy_tester/runtime/stdout.log outputs/<date>/<id>/logs/ivy_tester/ivy_tester_entrypoint.log
```
Expected: ≥ 1 `> frame.ping.handle(`, ≥ 1 `> ping_packet_event(`, ≥ 1 `<` line for the pong, no `assertion_failed`, `exit code` absent (success) — the M0 gate. If Ivy still does not exchange, follow the 08-21 plan's T0.6 Step 7 fallback clause (two sessions, then absolute measurements) and record the defect list in the diary.

### Task T6.1: Plugin glue — run command, coordination marker, `trace.json` verdict

**Files:**
- Modify: `$FORK/panther_veil.py:101-205`, `$FORK/config_schema.py:17-22` (`PantherVeilVersion` gains `client: dict`, `server: dict`), `$FORK/version_configs/minip/v0.yaml`
- Create: `$PANTHER/tests/unit/test_plugins/test_services/test_panther_veil_manager.py`

**Evidence:** core calls only `get_output_patterns` (`output_environment_mixins.py:61`), `set_collected_outputs` (`output_analyzer.py:143`) and `analyze_outputs` (`:147`); PASS iff `results["passed"]` is truthy (`:145-171`; saved to `analysis/analysis_results.json`). The run command flows `generate_run_command()` → `processor.py:180-225` → the entrypoint's `FULL_CMD="{{command_binary}} {{command_args}}"` under `setsid bash -c` (`entrypoint.sh.jinja:650-656,748`), where `$(resolve_hostname svc dotted)` is evaluated (`:239,317`). Every non-tester service waits up to 300 s for `/app/coordination/*ivy*_ready` and then **exits 1** (`base_network_environment.py:475-497`) — the veil tester must write `<service>_ivy_ready` in its compile phase or the IUT never starts; clients wait for `*server*_ready` (`:502-527`), written after the server's post-compile step, milliseconds before `miniP_server` binds. Collected outputs arrive as `{"trace_json_panther_veil_client": {"DockerComposeEnvironment": "/abs/path/trace.json"}}` (`output_environment_mixins.py:40-80,194`; `output_aggregator.py:184-223`); the file lands at `outputs/<date>/<id>/logs/<service>/panther_veil/trace.json`.

- [ ] **Step 1: Tests first** — `test_panther_veil_manager.py` (`pytestmark = pytest.mark.unit`; construct the manager as `test_panther_veil_config.py` does, plus `patch("subprocess.run")`):
```python
import json
from unittest.mock import patch
import pytest
from panther.config.core.models import ProtocolConfig
from panther.plugins.services.testers.panther_veil.config_schema import PantherVeilConfig
from panther.plugins.services.testers.panther_veil.panther_veil import PantherVeilServiceManager

pytestmark = pytest.mark.unit

def _manager():
    proto = ProtocolConfig(name="minip", version="v0", role="client", target="ping_pong_server")
    cfg = PantherVeilConfig(name="panther_veil_client", protocol=proto, seed=7, iterations=50, timeout=120,
                            version=PantherVeilConfig.load_version(protocol_version_override="v0"))
    with patch("subprocess.run"):
        return PantherVeilServiceManager(cfg, "testers", proto, "panther_veil")

def test_run_command():
    cmd = _manager().generate_run_command()
    assert cmd["working_dir"] == "/opt/panther_veil"
    assert cmd["command_binary"] == "./.lake/build/bin/panther_veil_minip"
    for needle in ("--seed 7", "--iterations 50", "--timeout-ms 120000", "--log-dir /app/logs/panther_veil",
                   "--server $(resolve_hostname ping_pong_server dotted):4443",
                   "--client $(resolve_hostname panther_veil_client dotted):4997"):
        assert needle in cmd["command_args"]
    assert "'" not in cmd["command_args"] and "&#" not in cmd["command_args"]

def test_compile_phase_writes_ivy_ready_marker():
    assert any("_ivy_ready" in c for c in _manager().generate_compile_commands())

@pytest.mark.parametrize("verdict", ["pass", "spec_violation", "timeout", "tester_bug"])
def test_analyze_outputs_reads_trace_json(tmp_path, verdict):
    p = tmp_path / "trace.json"
    p.write_text(json.dumps({"verdict": verdict, "exit_code": 0 if verdict == "pass" else 1,
                             "reason": "", "seed": 7, "iterations_done": 50}))
    m = _manager()
    m.set_collected_outputs({"trace_json_panther_veil_client": {"DockerComposeEnvironment": str(p)}})
    res = m.analyze_outputs()
    assert res["passed"] is (verdict == "pass") and res["verdict"] == verdict
    assert m.get_test_results()["success"] is (verdict == "pass")

def test_missing_trace_fails():
    m = _manager()
    m.set_collected_outputs({})
    res = m.analyze_outputs()
    assert res["passed"] is False and res["verdict"] == "missing_trace"
```
Run: `pytest tests/unit/test_plugins/test_services/test_panther_veil_manager.py -q --no-cov`. Expected: all fail on the stubs.

- [ ] **Step 2: Implement** — in `panther_veil.py` replace the stub bodies:
```python
WORKING_DIR = "/opt/panther_veil"
BINARY = "./.lake/build/bin/panther_veil_minip"

    def _ports(self) -> Tuple[int, int]:
        """Return ``(server_port, client_port)`` from the version yaml, with minip defaults."""
        version = getattr(self.service_config_to_test, "version", None)
        client = dict(getattr(version, "client", None) or {})
        return (client.get("target", {}).get("port", 4443), client.get("network", {}).get("port", 4997))

    def generate_compile_commands(self):
        # Core makes every IUT wait for a `*ivy*_ready` marker (base_network_environment.py:475-497).
        return [f'mkdir -p /app/coordination && echo "ready_$(date +%s)" > /app/coordination/{self.service_name}_ivy_ready']

    def generate_pre_run_commands(self):
        # The server's ready marker precedes its bind by milliseconds; one second is ample.
        return [f"mkdir -p /app/logs/{self.OUTPUT_DIR}", "sleep 1"]

    def get_output_patterns(self):
        return [("trace_json", f"{self.OUTPUT_DIR}/trace.json"), ("metrics_json", f"{self.OUTPUT_DIR}/metrics.json"),
                ("tester_log", f"{self.OUTPUT_DIR}/tester.log"), ("runtime_stdout", "runtime/stdout.log"),
                ("runtime_stderr", "runtime/stderr.log"), ("coordination_log", "coordination.log")]

    def generate_deployment_commands(self) -> str:
        server_port, client_port = self._ports()
        cfg = self.service_config_to_test
        target = self.service_targets or "ping_pong_server"
        return " ".join([f"--seed {cfg.seed}", f"--iterations {cfg.iterations}",
                         f"--server $(resolve_hostname {target} dotted):{server_port}",
                         f"--client $(resolve_hostname {self.service_name} dotted):{client_port}",
                         f"--timeout-ms {cfg.timeout * 1000}", f"--log-dir /app/logs/{self.OUTPUT_DIR}"])

    def generate_run_command(self):
        return {"working_dir": WORKING_DIR, "command_binary": BINARY, "command_args": self.generate_deployment_commands(),
                "timeout": self.service_config_to_test.timeout + 30, "command_env": {}}

    def _trace_document(self):
        for key, value in self._collected_outputs.items():
            if not key.startswith("trace_json"):
                continue
            if isinstance(value, dict):
                value = next(iter(value.values()), None)
            if not isinstance(value, str):
                continue
            path = Path(value)
            return json.loads(path.read_text() if path.is_file() else value)
        return None

    def _verdict(self, verdict, doc=None, errors=None):
        doc = doc or {}
        passed = verdict == "pass"
        return {"passed": passed, "success": passed, "verdict": verdict, "exit_code": doc.get("exit_code"),
                "reason": doc.get("reason", ""), "seed": doc.get("seed"), "iterations_done": doc.get("iterations_done"),
                "errors": errors if errors is not None else ([] if passed else [f"{verdict}: {doc.get('reason', '')}"]),
                "analysis_summary": f"panther_veil verdict={verdict} exit_code={doc.get('exit_code')} iterations={doc.get('iterations_done')}"}

    def analyze_outputs(self):
        try:
            doc = self._trace_document()
        except (OSError, ValueError) as exc:
            return self._verdict("unreadable_trace", errors=[str(exc)])
        if doc is None:
            return self._verdict("missing_trace", errors=["trace.json not collected"])
        return self._verdict(doc.get("verdict", "unknown"), doc)

    def set_collected_outputs(self, outputs):
        self._collected_outputs = outputs if isinstance(outputs, dict) else {}
        analysis = self.analyze_outputs()
        self.final_analysis_res = {"success": analysis["passed"], "passed": analysis["passed"], "test_name": self.get_test_name(),
                                   "role": str(self.role), "outputs": self._collected_outputs, "analysis": analysis, "errors": analysis["errors"]}

    def get_test_results(self):
        return self.final_analysis_res or {"success": False, "passed": False, "errors": ["not run"]}
```
Keep Google-style docstrings on every method (CLAUDE.md); `import json`. In `config_schema.py` add `client: Dict[str, Any] = Field(default_factory=dict)` and `server: Dict[str, Any] = Field(default_factory=dict)` to `PantherVeilVersion`; replace `version_configs/minip/v0.yaml` by:
```yaml
version: "v0"
commit: "feat/spike"
client:
  binary: {dir: "/opt/panther_veil", name: "./.lake/build/bin/panther_veil_minip"}
  network: {port: 4997}
  target: {port: 4443}
```
If `get_test_name` does not exist on the mixin (`grep -n "def get_test_name" $PANTHER/panther/plugins/services/testers/*.py`), use `self.service_config_to_test.test`.

- [ ] **Step 3: Run** — `pytest tests/unit/test_plugins/test_services -q --no-cov -k "veil or ping_pong"`. Expected: all pass. Also `grep -n "ivy\*_ready\|\*ivy\*" $PANTHER/panther/plugins/environments/network_environment/base_network_environment.py` to confirm the marker glob is still what the evidence says; if core has since generalised it, adapt the marker name and this step's evidence line.

- [ ] **Step 4: Commit (two repos)** — fork: `git add panther_veil.py config_schema.py version_configs/minip/v0.yaml && git commit -m "feat(plugin): run command, ivy_ready coordination marker, trace.json verdict analysis"`; PANTHER: `git add tests/unit/test_plugins/test_services/test_panther_veil_manager.py panther/plugins/services/testers/panther_veil && git commit -m "test: panther_veil manager (run command, verdict analysis); bump submodule"`.

### Task T6.2: Tester image

**Files:** replace `$FORK/Dockerfile`; modify `$FORK/.dockerignore` (add `__pycache__/`, `*.pyc`, `.claude/`, `.github/`, `scripts/measure/results/`).

- [ ] **Step 1: Prerequisite (D25)** — `curl -sIL https://github.com/abdoo8080/cvc5/releases/download/cvc5-1.3.2/cvc5-Linux-arm64-static.zip | grep -m1 HTTP` (lean-cvc5's lakefile picks `Linux-arm64-static`). Expected `200`/`302`. If not, the image must build `linux/amd64` (emulated, hours) — report and stop.

- [ ] **Step 2: Dockerfile**
```dockerfile
# PANTHER passes BASE_IMAGE=panther_base_service:… (docker_builder.py:1039-1058); deliberately not used:
# that Ubuntu 20.04 base lacks the clang/libc++ lean-cvc5 links against (fork CI panther.yml).
FROM ubuntu:24.04
ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git unzip build-essential \
      clang lld libc++-dev libc++abi-dev iproute2 iputils-ping netcat-openbsd \
    && update-alternatives --install /usr/bin/cc cc /usr/bin/clang 100 && rm -rf /var/lib/apt/lists/*
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /opt/panther_veil
COPY . .
# -R is mandatory: Lake stores -K options in the lakefile trace (lakefile.lean:94-96).
RUN (lake exe cache get || lake exe cache get) \
    && (lake build -R -KskipWidget=1 panther_veil_minip || (rm -rf .lake/packages/cvc5 && lake build -R -KskipWidget=1 panther_veil_minip)) \
    && test -x .lake/build/bin/panther_veil_minip && mkdir -p /app/logs/panther_veil
ENTRYPOINT ["/bin/bash", "-l", "-c"]
```
(`docker_builder.py:1061` merges build args with the framework's winning; unused `ARG`s are harmless.)

- [ ] **Step 3: Build locally (user, sandbox off)** — `cd $FORK && docker build --platform linux/arm64 -t panther_veil:dev . && docker run --rm panther_veil:dev "./.lake/build/bin/panther_veil_minip --help"`. Expected: usage text. Record the build time and image size in the diary.

- [ ] **Step 4: Commit** — fork: `git add Dockerfile .dockerignore && git commit -m "build: tester image (ubuntu 24.04, elan, mathlib cache, lean-cvc5 retry)"`; PANTHER: `git add panther/plugins/services/testers/panther_veil && git commit -m "chore(submodule): bump panther_veil (tester image)"`.

### Task T6.3: IUT variants for the gate-3 mutant table

**Files:** create `$PP/src/{fast,slow,m1_pong_as_ping,m2b_truncated,m3_no_timestamp,m4_double_pong,m5_unsolicited}/` (copies of `src/functional/`), `$PP/version_configs/<variant>.yaml`; modify `$PANTHER/panther/plugins/protocols/client_server/minip/minip.py:20`, `$PANTHER/tests/unit/test_plugins/test_services/test_ping_pong_config.py`.

- [ ] **Step 1: Test first** — parametrise over all twelve names (`flaky fail functional random vulnerable fast slow m1_pong_as_ping m2b_truncated m3_no_timestamp m4_double_pong m5_unsolicited`): `v = PingPongConfig.load_version(protocol_version_override=name)`; assert `v.version == v.commit == name`, `v.server["network"]["source"] == "0.0.0.0"`, and `(SRC / name / "miniP_server.c").read_text()` contains `#include "delay.h"`. Run; expected: the seven new names fail.

- [ ] **Step 2: Create the variants**
```bash
cd $PP && for v in fast slow m1_pong_as_ping m2b_truncated m3_no_timestamp m4_double_pong m5_unsolicited; do
  cp -R src/functional src/$v
  sed "s/^version: .*/version: \"$v\"/; s/^commit: .*/commit: \"$v\"/" version_configs/functional.yaml > version_configs/$v.yaml
done
```
Edits, anchored on `src/functional/miniP_server.c` line numbers (`grep -n "MIN_DELAY\|TIMEOUT\|encode_msg\|send(fd\|poll(" src/<v>/miniP_server.c src/<v>/delay.h` first — the line numbers below are those of `functional` today):
- `fast`: `delay.h` → `int MIN_DELAY = 0; int SAFETY_MARGIN = 3; int TIMEOUT = 3; int IDLE_TIMEOUT = 30;`; line 37 → `int range = (TIMEOUT - MIN_DELAY - SAFETY_MARGIN) * 1001; int sl = range > 0 ? rand() % range : 0;`; line 49 → `ret = poll(fds, 1, IDLE_TIMEOUT * 1000);` (zero pong delay, 30 s idle so a measurement run can never lose the server between pings).
- `slow`: `delay.h` → `int MIN_DELAY = 3; int SAFETY_MARGIN = 0; int TIMEOUT = 4;` (3–4 s, same mechanism as `fail`).
- `m1_pong_as_ping`: line 41 `encode_msg(&buf, 1, "pong", 3, …)`.
- `m2b_truncated`: line 44 `send(fd, (void*) &buf, 13, 0) != 13`.
- `m3_no_timestamp`: line 44 `send(fd, (void*) &buf, 5, 0) != 5`.
- `m4_double_pong`: duplicate the `send` block (lines 44–47).
- `m5_unsolicited`: after line 48 insert `static int extra = 0; if (!extra) { extra = 1; usleep(300000); if (send(fd, (void*) &buf, sizeof(struct msg), 0) != sizeof(struct msg)) { perror("send"); exit(EXIT_FAILURE); } }`.
Registry: `minip.py:20` → `versions=["flaky", "fail", "functional", "random", "vulnerable", "fast", "slow", "m1_pong_as_ping", "m2b_truncated", "m3_no_timestamp", "m4_double_pong", "m5_unsolicited"]`.

- [ ] **Step 3: Verify; commit** — `for v in $PP/src/*/; do cc -fsyntax-only -Wno-deprecated-declarations $v/miniP_server.c || echo "FAIL $v"; done` (no `FAIL`); `pytest tests/unit/test_plugins/test_services/test_ping_pong_config.py -q --no-cov` (pass). `cd $PANTHER && git add panther/plugins/services/iut/minip/ping_pong/src panther/plugins/services/iut/minip/ping_pong/version_configs panther/plugins/protocols/client_server/minip/minip.py tests/unit/test_plugins/test_services/test_ping_pong_config.py && git commit -m "feat(minip-iut): gate-3 mutant variants (fast, slow, m1-m5)"`.

### Task T6.4: Experiment config and the end-to-end run (M6 gate)

**Files:** create `$PANTHER/experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`.

- [ ] **Step 1: Config** — copy `experiment_config_panther_ivy_minip.yaml`; set `docker.target_platform: linux/arm64` (D25), test name `"MiniP Ping/Pong Server Compliance (panther_veil)"`, `steps: {wait: 150}`, keep the `ping_pong_server` stanza (`timeout: 200`), replace the tester stanza by:
```yaml
      panther_veil_client:
        name: panther_veil_client
        timeout: 120
        implementation:
          name: panther_veil
          type: testers
          test: ping_server_test
          seed: 1
          iterations: 40
        protocol:
          name: minip
          version: v0
          role: client
          target: ping_pong_server
```
(`implementation.*` keys unknown to `ImplementationConfig` are lifted onto the typed config — `config/core/components/builders.py:320-333`; 40 events ≈ 10 exchanges at the functional server's 1–2 s pong delay.)

- [ ] **Step 2: Validate** — `panther config validate --config experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`. Expected: valid.

- [ ] **Step 3: Run (user, sandbox off)** — `panther run --config experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`. Expected: `outputs/<date>/<id>/logs/panther_veil_client/panther_veil/trace.json` with `"verdict": "pass"`; `outputs/<date>/<id>/analysis/analysis_results.json` shows `panther_veil_client … "passed": true`; `test.log` reports the test completed successfully. If the tester's `runtime/stdout.log` shows `--client is required` or a bind error, the `resolve_hostname` substitution did not run — inspect `logs/panther_veil_client/panther_veil_client_entrypoint.log` and the rendered `FULL_CMD`. If the server exited early, switch `protocol.version` to `fast`.

- [ ] **Step 4: Commit** — `git add experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml && git commit -m "config(minip): panther_veil vs ping_pong functional experiment"`.

**M6 gate report:** the run's `trace.json`, `metrics.json`, `analysis_results.json` excerpt, wall-clock, and the Ivy baseline outcome from T6.0 Step 5.

---

## 8. Milestone M7 — Measurement harness, gate runs, memo

### Task T7.1: Measurement harness

**Files:** create `$FORK/scripts/measure/{__init__.py,run_matrix.py,parse_outputs.py,report.py,gen_scaling.py,expected_classes.py}` (the last one freezes the gate-3 expected-class table per §4.4, with D27's row marked pending sign-off), `$FORK/scripts/measure/tests/{conftest.py,test_parse_outputs.py,test_report.py,fixtures/*.txt}`, `$FORK/PantherTest/Scaling/` (generated, not imported by `PantherTest.lean`); modify `$IVY/config_schema.py:200-206`, `$IVY/ivy_command_mixin.py:266-276`, `$IVY/panther_ivy.py:721-745`, `$IVY/tests/test_ivy_command_mixin.py`.

**Evidence:** Ivy's raw stdout is `outputs/<ts>/<idx>_<test>/logs/ivy_tester/runtime/stdout.log` (3 header lines; entrypoint `:730-748`), its exit code only in `logs/ivy_tester/ivy_tester_entrypoint.log` (`… entrypoint complete with errors (exit code: N)`, `:806-808`); `timeout N` wraps every command (`:687-689`) so 124 is a harness timeout. Ivy `seed` is read only from `version_configs/minip/<version>.yaml` `parameters.seed` (`ivy_command_mixin.py:163-192`, overwritten by `plugin_factory.py:349-351`) — per-run seeds need `seed: Optional[int]` on `PantherIvyConfig` and `params["seed"] = service_config.seed` after `ivy_command_mixin.py:276`. Containers are removed at teardown (`docker_compose_lifecycle_manager.py:350-365`) and the binary's stdout goes to a file, so per-line timing must be stamped in-container (D26). Ivy's `test_iters` counts generated events, reader reads and timer firings (`ivy_to_cpp.py:7828-7987`). minip's `net` catches `deser_err` and prints `BAD PACKET RECEIVED` on stderr without exiting (`network_implementation.ivy:358`) → D27.

- [ ] **Step 1: Ivy plugin changes (D26), tests first** — in `$IVY/tests/test_ivy_command_mixin.py` add a test that a config with `seed=11` renders `seed=11` in the client command, and one that `stdout_timestamps=True` renders `command_binary == "/bin/bash"` and `command_args` containing `stdbuf -oL` and `$EPOCHREALTIME`. Then: `config_schema.py` (`PantherIvyConfig`): `seed: Optional[int] = Field(default=None, description="Per-run generator seed; overrides version_configs parameters.seed")`, `stdout_timestamps: bool = Field(default=False, description="Prefix every stdout line with $EPOCHREALTIME (measurement runs)")`; `ivy_command_mixin.py` after line 276: `if getattr(service_config, "seed", None) is not None: params["seed"] = service_config.seed`; `panther_ivy.py` `generate_run_command` (`:721-745`): when `stdout_timestamps`, return `command_binary="/bin/bash"`, `command_args=f"-o pipefail -c 'stdbuf -oL {binary} {args} | while IFS= read -r l; do printf \"%s %s\\n\" \"$EPOCHREALTIME\" \"$l\"; done'"` (bash 5 in `ubuntu:20.04`; pipefail keeps the binary's exit code). `cd $IVY && pytest tests/test_ivy_command_mixin.py -q` → pass; `git add config_schema.py ivy_command_mixin.py panther_ivy.py tests/test_ivy_command_mixin.py && git commit -m "feat(minip): per-run seed and timestamped stdout for measurement runs"`.

- [ ] **Step 2: Parser tests first** — `scripts/measure/tests/test_parse_outputs.py` with fixtures under `tests/fixtures/` (`.txt`): `classify_ivy(stdout, stderr, exit_code)` → `("spec_violation", "<msg>")` for an `assertion_failed("…")`/`assumption_failed("…")` marker regardless of exit code (Ivy exits 1 except inside `_finalize`), `("bad_packet_dropped", "")` for `BAD PACKET RECEIVED` on stderr with no stdout marker, `("crash", "")` for exit 134/139 or a hexdump, `("timeout", "")` for 124, `("none", "")` for exit 0 and no marker; `ivy_events(stdout)` skips the three header lines, parses the optional `^\d+\.\d+ ` stamp and keeps `[<>] name(args)` lines (`_shared.py:19` widened); `veil_record(trace_json, metrics_json)` maps `verdict` + D21 fields; `entropy(counts)` on known distributions; `parse_scaling_lines`. Run `cd $FORK && python3 -m pytest scripts/measure/tests -q` → fail.

- [ ] **Step 3: `parse_outputs.py`** — one record per run: `{run_id, tester, variant, seed, exit_code, verdict_class, reason, events_gen, events_recv, first_ms, last_ms, ms_per_event, solver: {queries, sat, unsat, unknown, p50_ms, p95_ms, max_ms, relaxations}, first_detection_iteration, gen_sequence}`; Ivy sources per the evidence above; Veil from `logs/panther_veil_client/panther_veil/{trace.json,metrics.json}` (`ms_per_event = wall_ms / iterations`; `p50/p95` from `per_action` totals — only means and max are available, say so in the record). Tests pass.

- [ ] **Step 4: `run_matrix.py`** — `--matrix default --dry-run | --run [--only GLOB]`: loads the two experiment YAMLs, patches `services.ping_pong_server.protocol.version`, Ivy `internal_iterations_per_test=200`/`seed`/`stdout_timestamps: true`, Veil `iterations=200`/`seed`, writes `results/<run_id>/experiment.yaml`, runs `panther run --config <yaml>` as a subprocess with `cwd=$PANTHER` (one process per run — `EventManager`/`LoggerFactory`/`PluginManager` are process globals, `experiment_manager.py:189-232`), finds `outputs/*` created after the start, appends a record to `results/runs.jsonl`. Default matrix (D28): `fast` × seeds 1–5 × both testers; `functional` × seeds 1–2 × both; `m1_pong_as_ping, m2b_truncated, m3_no_timestamp, fail, flaky, slow` × seed 1 × both; `m4_double_pong, m5_unsolicited` × seeds 1–5 × both (≈ 46 runs). `--dry-run` prints the table.

- [ ] **Step 5: `gen_scaling.py` + `report.py`** — `gen_scaling.py` writes `PantherTest/Scaling/Scale{0,10,100,1000}.lean`: a `veil module ScaleN` in the shape of `PantherTest/Toy.lean` with `individual f0 … f(N-1) : BitVec 8`, `individual x : Bool`, `action step (generating : Bool) (now_ms : BitVec 64) (v : BitVec 8) { require v > 3 ∧ v ≠ f0 … }`, `#gen_spec`, `#gen_tester [step]`, and an unguarded `#eval` copied from `PantherTest/Sampler.lean`'s latency block that binds every `stateSyms` symbol (R24 pricing) and times 1000 `Sampler.sample` calls, printing `scaling N=<n> samples=1000 total_ms=<t> relaxations=<r> queries=<q>`. Table: `for n in 0 10 100 1000; do lake env lean PantherTest/Scaling/Scale$n.lean; done | python3 scripts/measure/parse_outputs.py --scaling > scripts/measure/results/scaling.jsonl`. `report.py --results DIR --out FILE` renders: provenance (SHAs of PANTHER/`$IVY`/`$FORK`/upstream Veil, platform per tester), Gate 1 (per tester: runs, events, ms/event median+IQR, solver calls/s, relax/iter, ratio vs the 0.3× threshold), the scaling table, Gate 2 (toy `Toy.step` histogram over the 11 legal values, `H = −Σ p log₂ p` normalised by `log₂ 11`, χ² vs uniform; minip 1-gram/2-gram action-choice entropies from `trace.json` `gen` events and Ivy `>` lines, same seeds), Gate 3 matrix (expected/observed/match/first-detection iteration, with D27's amended row marked), Gate 4 (LOC of `Panther/ PantherTest/ *.py scripts/measure` via `cloc` if present else the in-script counter), threats to validity, go/no-go placeholders. Tests in `tests/test_report.py` on fixture records.

- [ ] **Step 6: Dry run; commit** — `python3 scripts/measure/run_matrix.py --dry-run` prints the matrix; `python3 -m pytest scripts/measure/tests -q` passes. `cd $FORK && git add scripts/measure PantherTest/Scaling .dockerignore && git commit -m "feat(measure): matrix runner, parsers, gate report, scaling probe"`; PANTHER submodule bump commit.

### Task T7.2: Run the gates (user runs everything; sandbox off)

- [ ] **Step 1: Pre-registration** — record the user's dated decision on D27 in the diary (entry #24) **before** any mutant run; the expected-class table the report checks against is frozen in `scripts/measure/expected_classes.py` in that commit.
- [ ] **Step 2: One Ivy run first** — `python3 scripts/measure/run_matrix.py --run --only 'ivy_fast_s1'`; inspect `results/runs.jsonl` (timestamps present, `verdict_class none`, events > 0). Then `--only 'veil_fast_s1'`.
- [ ] **Step 3: The matrix** — `python3 scripts/measure/run_matrix.py --run` (≈ 46 runs; Ivy compiles in-container each run, ≈ 2–4 min each). Then the scaling table (T7.1 Step 5).
- [ ] **Step 4: Report** — `python3 scripts/measure/report.py --results scripts/measure/results --out $PANTHER/docs/superpowers/specs/2026-XX-XX-nct-lean4-spike-memo.md`.
- [ ] **Step 5: Commit the data** — `cd $FORK && git add -f scripts/measure/results/*.jsonl scripts/measure/results/*/experiment.yaml && git commit -m "data: spike gate runs"`.

### Task T7.3: Memo and go/no-go

**Files:** `$PANTHER/docs/superpowers/specs/<date>-nct-lean4-spike-memo.md` (rendered by T7.2 Step 4, then edited).

- [ ] **Step 1: Sections** — fill provenance; copy the port diary's index table and entries #17–#24; `#gen_tester` translation coverage (4/4 minip actions; constructs rejected: `Nat`, structures, `Option`, quantifiers, non-scalar fields; theory immutables supported since R32); Veil internals touched (`Veil/Frontend/DSL/State/Types.lean` `typeExprToSyntax`, upstream `300c305e`); upstream Veil defects found (diary #17 `sat trace` on `BitVec` state, #18 `#check_invariants` with a `BitVec` invariant); Ivy baseline defects found and fixed (AR-1 list + the three PANTHER IUT defects of T6.0); threats to validity (at least: iteration-count definitions differ — I1 vs `test_iters` reads/timers; Ivy compiles in-container, only first→last event timing compared; timestamp mechanisms differ (bash `read` loop vs `IO.monoMsNow`); platform asymmetry (Ivy amd64 emulated, Veil arm64 native, D25); D27 amendment; m4/m5 races and n ≤ 5 seeds; cvc5 vs z3 seeding regimes; Gate 2 toy has no Ivy counterpart); go/no-go against §9 and the Checkpoint-2 QUIC Initial-flight risk (AR-18).
- [ ] **Step 2: Commit** — `cd $PANTHER && git add -f docs/superpowers/specs/<date>-nct-lean4-spike-memo.md && git commit -m "docs: NCT-in-Lean4 spike measurements memo and go/no-go"`.
- [ ] **Step 3: Memory** — update `~/.claude/projects/-Users-elniak-Documents-Documents-Work-Project-Protocol-Testing-Security-PANTHER-master/memory/nct-lean4-feasibility.md` (outcome, D18–D28) and write `handoff-<date>-nct-lean4-spike-m7.md` (completed / remaining / resume commands / open questions) with one index line in `MEMORY.md`; retire the stale "nothing executed" line of `handoff-2026-08-21-nct-lean4-spike-plan.md` in the index.

---

## 9. Verification and gates

| Gate | Evidence | Who |
|---|---|---|
| Step 0 | `git status -sb` shows both branches tracking `origin`; baseline build + pytest green | executor (push: user) |
| M5 | `lake build -R -KskipWidget=1 Panther PantherTest panther_veil_minip` green; the eight-line loopback verdict table; `panther_veil_minip --help` exit 0 | executor |
| M0 closure | Ivy baseline run shows ≥ 1 `> frame.ping.handle(`, ≥ 1 `> ping_packet_event(`, ≥ 1 `<` line, no `assertion_failed` | user runs (Docker) |
| M6 | `panther run` panther_veil vs `ping_pong functional` ⇒ `trace.json` `"verdict": "pass"`, `analysis_results.json` `passed: true` | user runs (Docker) |
| M7 | memo with the four gate tables, D27 sign-off recorded, threats listed | executor + user |

Full-suite check before the M6 and M7 gate reports: `cd $PANTHER && pytest tests/ -n auto -m unit -q` (report pass/fail counts) and `cd $FORK && lake build -R -KskipWidget=1 Panther PantherTest panther_veil_minip`.

## 10. Execution model

superpowers:subagent-driven-development, one fresh **blocking** subagent per task (never named/background agents — their reports arrive only at turn end), the task text as its spec, TDD order inside each task, `lean_diagnostic_messages(<abs path under $FORK>)` as the inner loop and `lake build -R -KskipWidget=1 <target>` as the verification, explicit `git add <paths>`, one commit per task with the message given, submodule bump commit in PANTHER after each fork task. Tasks are sequential (each consumes the previous task's interfaces); no team dispatch. Sizing: every task is S–M (≤ 8 files written, ≤ 40k tokens); the executor announces and proceeds without a spend round-trip. Stop and report with evidence at the four gates above; ask the user to run every Docker/`panther run`/`git push` step.

If a task's assumption turns out false (an API name, a Veil internal, a Lean error unresolved in two attempts), stop that task, record the evidence in `$FORK/docs/panther/port-diary.md`, and ask — do not improvise a different architecture.

## 11. Risks

1. **`Selectable.one` / dedicated-thread receiver behaviour** (T5.1) — verified only from the toolchain sources, not by execution; the loopback test is the first run. Fallback recorded in T5.1 Step 4 (`Async.toIO`).
2. **`specializeAndExtractInitializer` argument shape** (T5.0) — the `variable` binders are passed by name; fall back to positional order from `Extract.lean:246-248`.
3. **Core's `*ivy*_ready` coupling** (T6.1) — if the marker command is ever dropped, the IUT exits after 300 s and the experiment fails silently; the unit test pins the marker.
4. **Ivy baseline may still not exchange** after T6.0 (M0 gate) — the 08-21 plan's fallback (absolute measurements) applies; T7's Gate 1/3 comparisons then become absolute.
5. **Platform asymmetry** (D25) and **race-prone mutants** (D28) — threats-to-validity items, not blockers.
6. **AR-18** (QUIC Initial-flight checkpoint) is unchanged and remains the largest post-spike risk; the memo restates it.

## 12. Self-review (writing-plans checklist, run 2026-08-26)

1. **Spec coverage:** §4.1 components → T5.1/T5.2/T5.3 (`Runtime/{Udp,Loop}`, `Scheduler`, `Minip/Main`); §4.2 data flow → T5.2 (draw/sample/execute-before-send/round-trip re-check/replay by tag/clock) + T5.0 (`after_init`); §4.3 verdicts/exit codes/PANTHER contract → T5.2, T5.3, T6.1; §4.4 unit/integration/baseline/gates → T5.4, T6.0 Step 5, T6.3, T6.4, T7.x; AR-12 → D19; AR-17 → T5.2; AR-14/15 → T6.3, T7.1, D26/D27; diary #20 → D21/`Conn.nowMs`; diary #8 markers → Step 0.3.
2. **Placeholder scan:** none; every code step carries its code; user-run steps carry exact commands and expected observations.
3. **Type consistency:** `Datagram{bytes,src,tMs}`, `Conn.{open,nowMs,sendTo,send,selfAddr,startReceiver,stop}`, `Config{seed,iterations,timeoutMs,queryTimeoutMs,echo}`, `Outcome{verdict,log,iterationsDone,metrics,finalState}`, `Loop.run M th conn ch outgoing replay cfg`, `Bind.{bindTheory,bindState}`, `Scheduler.draw`, `NctModule.init`, `Minip.Tester.run client server cfg`, `FakeServer.{Behaviour,start,Server.addr,Server.stop}` are used with these names throughout; the Python names `WORKING_DIR`, `BINARY`, `_ports`, `_trace_document`, `_verdict` match between test and implementation.
