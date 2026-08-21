# NCT-in-Lean 4 Spike (`panther_veil`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Build, inside the `ElNiak/panther-veil` fork of Veil, a PANTHER tester plugin `panther_veil` whose minip client tester generates protocol-legal packets by randomized SMT sampling (Ivy's NCT algorithm), checks the IUT's replies against the same Veil spec, runs through PANTHER against the `ping_pong` server, and produces the §9 go/no-go measurements memo.

**Architecture:** One new Lean namespace `Panther/` in the fork (sampler over lean-cvc5, `#gen_tester` command emitting per-action SMT templates through Veil's `veil_bmc` prefix + lean-smt, oracle over Veil's executable semantics, libuv UDP runtime, serdes, trace) plus the root Python glue PANTHER expects (1:1 with `panther_ivy`); the minip spec is a `veil module` with scalar state and `generating`/`now_ms` action parameters. See Part I (§1–§8) for the approved design and the adversarial dispositions.

**Tech Stack:** Lean `leanprover/lean4:v4.28.0` (the fork's `lean-toolchain`), Veil @ upstream `300c305e`, lean-smt `verse-lab@v4.28.0-for-veil-experimental`, lean-cvc5 `ef0efbf` (cvc5 1.3.2 prebuilt), Mathlib v4.28.0 (`lake exe cache get`), Plausible, `Std.Internal.IO.Async` (UDP/timers), Python 3.10+ / Pydantic / Jinja2 (PANTHER plugin), Docker, `lean-lsp` MCP (optional: `lean_diagnostic_messages`, `lean_run_code`, `lean_build`).

**Spec:** Part I of this file (design, decisions D1–D17, verified API surface §3.6, adversarial dispositions §8) and the feasibility overview `docs/superpowers/specs/2026-08-20-nct-lean4-feasibility.md` (lean-tester worktree, commit `935749c0a`) — the plan argues from both; executors read both.

## Global Constraints

- Toolchain: `leanprover/lean4:v4.28.0` via the fork's `lean-toolchain`; never edit that file; build only our targets: `lake build -KskipWidget=1 Panther panther_veil_minip PantherTest` (bare `lake build` drags in Veil's widget/npm targets).
- Repos and paths: `PANTHER=/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/.claude/worktrees/lean-tester` (branch `worktree-lean-tester`); the fork is developed **in place as the submodule** `FORK=$PANTHER/panther/plugins/services/testers/panther_veil` (remote `https://github.com/ElNiak/panther-veil.git`, branch `feat/spike`, upstream pinned at `300c305e`); panther_ivy sources for reference at `IVY=/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/panther/plugins/services/testers/panther_ivy`.
- SMT-visible spec (state fields and action parameters) uses only `BitVec k`, `Bool`, Veil `enum`s — never `Nat`, `UInt8`, `Option`, `List`, structures (§8 AR-7/AR-8); on `BitVec` use only the operations lean-smt's `Translate/BitVec.lean` covers (`=`, `<`/`≤` unsigned, `+`, `-`, `*`, `&&&`, `|||`, `^^^`, `~~~`, shifts by a `BitVec`, `++`, zero/sign-extend) — never `extractLsb`, `toNat`, `setWidth`, Nat-amount shifts or BitVec↔Nat casts inside a `require`.
- Every exported/replayed action's first two parameters are `(generating : Bool) (now_ms : BitVec 64)` (D17 amended).
- Ivy parity rules are normative: weighted scheduler with +5.0 idle weight and immediate redraw on unsat; no deadlock verdict; frame dispatch by tag byte; `last_bp_ms` clock semantics; monitor inlining order "all prefixes (decl order) → body → all suffixes".
- Exit codes: 0 PASS, 1 IUT violation (`spec_violation`/`malformed_wire`), 2 tester bug, 3 wall-clock timeout; the PANTHER-facing verdict is `/app/logs/panther_veil/trace.json`.
- Commits: one logical change per commit, conventional messages, `git add <explicit paths>` (never `-A`/`.`), never `--no-verify`; PANTHER `docs/` is gitignored → `git add -f` for plan/memo files; Docker/`panther run` steps require the sandbox off (the user runs them or approves).
- Lean tasks are verified by `lake build -KskipWidget=1 <target>` of the touched target; Python tasks by `pytest tests/... -q` from `$PANTHER` with the venv active.
- **Lean MCP/LSP tooling (installed 2026-08-21):** the user-scope `lean-lsp` MCP server (`uvx lean-lsp-mcp`, no fixed project path — it detects the Lean project from the **absolute** file path passed to each tool, so always pass paths under `$FORK`). Use it as the fast inner loop before `lake build`: `lean_diagnostic_messages(<abs .lean path>)` after every edit; `lean_run_code` (snippet with imports) for `#check`/`#eval` probes; `lean_hover_info`, `lean_declaration_file`, `lean_local_search`, `lean_file_outline` for API lookups in Veil/lean-smt/lean-cvc5 (`.lake/packages/...`) instead of grepping; `lean_goal`/`lean_multi_attempt` when writing the Lean-side tests or any proof; `lean_build` once after T0.2 (and after adding new dependencies) so the server indexes the project — it is slow, do not call it per edit. The `lean4-skills` plugin (v4.6.9: a `lean4` skill, agents, hooks, `GUARDRAILS.md`) is installed; invoke its skill when editing `.lean` files if it is listed in the session.

---

# Part I — Approved design (2026-08-21)

## 1. Context

The feasibility overview `docs/superpowers/specs/2026-08-20-nct-lean4-feasibility.md` (lean-tester worktree, commit `935749c0a`) concluded that Network-centric Compositional Testing (NCT — the Ivy-based methodology behind `panther_ivy`) can be reimplemented on Lean 4, but that the dominant costs live outside a hand-written minip spike (elaborator breadth, model ports, QUIC-scale solving, crypto). Its §9 proposes a minip spike with four go/no-go gates followed by an elaborator checkpoint; its §10 lists nine open questions.

This plan turns §9 into an executable implementation plan under the decisions taken in the grill below. The most consequential change versus the feasibility doc: the spike is **not** a throwaway hand-written Lean spec. It is built **inside the user's fork of Veil** (`github.com/ElNiak/panther-veil`, created 2026-08-21, identical to upstream `verse-lab/veil` main @ `300c305e`) as the seed of a new PANTHER tester plugin named **`panther_veil`**, mounted exactly like `panther_ivy` (one repo = one plugin, git submodule at `panther/plugins/services/testers/panther_veil`).

Intended outcome: a measurements memo answering the §9 gates for minip, produced by a tester that already has the `panther_veil` plugin shape, plus a port diary and the evidence Checkpoint 2 needs.

## 2. Decisions log (grill, 2026-08-21)

| # | Question | Decision | Rationale / consequence |
|---|----------|----------|-------------------------|
| D1 | Spike purpose | **Seed of `panther_veil`** — plugin glue (config schema, Dockerfile, templates, output analysis) from day 1 | Raises the quality bar on the Lean kernels; glue sized explicitly so it cannot silently eat the sampler/runtime work |
| D2 | Execution model | **Claude-driven, user reviews** | Plan = bite-sized TDD tasks with exact paths, commands, commit points; user reviews at milestones and runs Docker/measurement steps needing the sandbox off |
| D3 | Role of `panther-veil` (§10.1) | **Build the spike inside the fork** | Consequences: Lean **v4.28.0** (Veil's pin; elan switches per project), Mathlib via `lake exe cache get`, Apache-2.0, NodeJS only for the widget (excluded from the tester image) |
| D4 | Repo layout | **Whole plugin lives in `panther-veil`** (1:1 with `panther_ivy`) | Fork root gains `__init__.py`, `panther_veil.py`, `config_schema.py`, `Dockerfile`, `templates/minip/*.jinja`; Lean additions live in a new top-level namespace so upstream merges stay conflict-free |
| D5 | Plugin identity (§10.6) | **`panther_veil`** | Names the framework like `panther_ivy`; YAML `implementation.name: panther_veil` |
| D6 | Time-box | **Milestone-driven, no calendar** | Gates and milestones, no week numbers |
| D7 | Generation mechanism | **SMT sampler primary; enumeration as soundness oracle + throughput baseline** | Ivy-parity NCT core; Veil's `EnumerableTransitionSystem` enumerator cross-checks every sampled label ∈ enabled set |
| D8 | Solver (§10.2) | **cvc5 in-process via `lean-cvc5`** (already a Veil dependency, rev `ef0efbf`) | Z3/subprocess are fallbacks only |
| D9 | Toolchain (§10.5) | **Lean v4.28.0**, pinned by the fork's `lean-toolchain`; `Std.Internal.*` usage isolated behind one runtime module | v4.33.0 installed locally today is irrelevant until Veil upgrades |
| D10 | Model-port strategy (§10.3) | **Manual port + port diary; assist decision at Checkpoint 2** | Diary maps every Ivy construct met → Veil construct or gap |
| D11 | Pilot sequence (§10.4) | **minip → QUIC subset** (CoAP and BGP dropped) | Checkpoint 2 = **QUIC Initial-flight slice** with minimal crypto (HKDF + AES-128-GCM + header protection via a ~200-line libcrypto C shim), tester as client vs picoquic; picotls FFI deferred |
| D12 | Embedded C++ strategy (§10.7) | **Layered escape hatch**: shim-level `@[extern]` FFI for crypto/OS code (model sees plaintext, as Ivy's quic_shim/tls_picotls split); `immutable function` + FFI-backed instance for model-visible foreign computations | No DSL change for the checkpoint |
| D13 | Stdlib scope (§10.8) | **Map first, port on demand, track in diary** | `order`→Veil `Std.lean`/Lean `LE`; `collections`→`Array`/`List`/`Std.HashMap`; `random_value`→sampler; `file`→`IO.FS`; `timeout`/`udp_impl`→runtime; `serdes`→ByteArray layer |
| D14 | Staffing (§10.9) | **Solo + Claude-driven execution; scope fixed at QUIC subset**; engage verse-lab early on Zulip, no dependency | Full QUIC parity framed as a program |
| D15 | Tester role | **Client tester vs `ping_pong` server IUT** (mirrors `ping_server_test.ivy`) | Tester initiates; server variants hold the bugs; IUT listens on UDP 4443 |

## 3. Verified facts the plan relies on (2026-08-21)

### 3.1 Machine and toolchain
- `~/.elan` installed today 11:45; `lean 4.33.0` / `lake 5.0.0` (arm64-apple-darwin) at `~/.elan/bin` (not on the shell PATH); `elan` will fetch v4.28.0 on first `lake build` in the fork.
- `cvc5` not installed system-wide (lean-cvc5 ships its own); `z3 4.16.0` via pyenv shim; Docker present; **no panther_ivy/minip images built locally** → Ivy baseline needs the ~30 min first build. ARM64 caveat from project memory: use `z3_source: pip` + `target_platform: linux/arm64` for the Ivy image.
- `panther_ivy` submodule is **not initialised in the lean-tester worktree**; sources read from the `master` checkout (`…/PANTHER/master/panther/plugins/services/testers/panther_ivy`).

### 3.2 Veil (upstream main @ 300c305e, = panther-veil main)
- `lean-toolchain`: `leanprover/lean4:v4.28.0`; deps: `verse-lab/loom@upgrade-v4.28`, `verse-lab/lean-smt@v4.28.0-for-veil-experimental`, `lean-auto@v4.28.0-hammer`, `mathlib v4.28.0`, `plausible@55c8532`, `ProofWidgets4 v0.0.87`, `lean4-cli v4.28.0`, `abdoo8080/lean-cvc5@ef0efbf`.
- Layout (`.claude/CLAUDE.md` upstream): `Veil/Frontend/DSL` (syntax + semantics: `Action/{DoNotation,Elaborators,Extract,Semantics/{Definitions,WP,Theorems},Syntax}`, `Module/{Elaborators,Representation,Syntax,VCGen/{Common,Induction,Trace}}`, `State/{Concrete,ConcreteRegistry,Instances,Interface,Types}`), `Veil/Core/Tools/ModelChecker/{Interface,TransitionSystem,Trace,ExecutionOutcome,Concrete/*,Symbolic/TraceLang}`, `Veil/Core/Tools/Verifier/{Manager,Results,Server,TheoremDischarger}`, `Veil/Backend/SMT/{Model,Result,Preprocessing,Quantifiers}`, `VeilTest/` (run with `lake build VeilTest`), `Examples/Ivy/*` (14 hand-ported Ivy protocols), root `Dockerfile` (ubuntu:24.04 + elan).
- Execution API: `EnumerableTransitionSystem.tr : ρ → σ → outcomeSet` streaming `(label × ExecutionOutcome ε σ)` with `success | assertionFailure (error) (state) | divergence` (`ExecutionOutcome.lean`); relational `RelationalTransitionSystem.tr : ρ → σ → l → σ → Prop`; `Trace`/`Step` with JSON output (`Trace.lean`); `#model_check { type := Fin n } { theory }` and `#model_check interpreted …`; `ViolationKind.assertionFailure` = a `require`/`assert` failed during execution.
- SMT path (`Symbolic/TraceLang.lean`): `sat/unsat trace` builds `∀ binders th st0…stN, ¬(init ∧ tr th stᵢ (label args) stᵢ₊₁ ∧ …)` over the module's assembled RTS (`assembledRTS`, label constructors `labelTypeName ++ actionName`, `mod.actions`, `declarationAllParams`), discharges it through `Verifier.vcManager` + `TraceDischarger` (lean-smt → cvc5) **at elaboration time** (`CommandElabM`), and reads models back as `SmtResult.sat counterexamples` → `structuredJson`. Consequence: the runtime sampler needs an elaboration-time step that emits per-action SMT templates (as Ivy bakes SMT-LIB into C++) — *(pending: research-solver/veil on lean-cvc5 parsing vs term-building, and on lean-smt's translator API)*.
- DSL facts (docs/DSL-Reference.md): `type`/`param`/`enum`/`@[veil_decl] structure`; `individual`/`relation`/`function` (+`immutable`); `#gen_state`; `after_init`; `action` (external, = Ivy `export action`) vs `procedure` (= Ivy `action`); `transition` (two-state); keywords `require`/`assume`/`assert`/`let x :| P`/`pick`/`:= *`; `#gen_spec`; `#check_invariants`; `sat`/`unsat trace`. `BitVec n` works in SMT CTIs (`VeilTest/BitVectorCTI.lean`); `veil_var` models Ivy's `var` (commit aec72990).

### 3.3 panther_ivy plugin contract (what `panther_veil` mirrors)
- Root files: `__init__.py`, `panther_ivy.py` (`PantherIvyServiceManager` = `TesterServiceManagerMixin` + `ServiceManagerDockerMixin` + `TesterManagerEventMixin` + Ivy mixins), `config_schema.py` (`PantherIvyConfig`: `test`, `iterations_per_test`, `internal_iterations_per_test`, `timeout`, `log_level_*`, …), `Dockerfile`(+`.buildkit`), `templates/<protocol>/{client,server}_command[_structured].jinja` (generic env-vars + `command_args` rendering), `protocol-testing/<protocol>/`, `version_configs/`. 4-phase command pipeline: pre-compile → compile → runtime → test. Role inversion via `oppose_role()`. `.gitmodules` entry: `url = https://github.com/ElNiak/PANTHER-Ivy.git`.
- *(pending: explore-harness — exact abstract methods, TEST_IMPL injection, output collection, pass/fail parsing, plugin discovery, test patterns.)*

### 3.4 minip (the protocol to port) — `protocol-testing/minip/`, 1,231 LOC / 19 files
- Wire format (IUT `miniP.h`, packed): `type1:u8` (0x01 ping / 0x02 pong), `msg[4]`, `type2:u8` (0x03 timestamp), `timestamp:u64` → **14 bytes**. Ivy deserializer reads the timestamp byte-reversed (big-endian); server writes host order and prints with `ntohl` — endianness is a known wart to preserve, not fix.
- Model: `ping_packet = { payload : frame.arr }`; frames `ping{data}`, `pong{data}`, `timestamp{time}`; state: `queued_frames`, `num_queued_frames`, `ping_frame_pending`, `timestamp_frame_pending`, `current_time`, `enough_wait`, `estimated_latency`, app-layer `ping_data`/`ping_packet_end`/`ping_pos` fed from `http_request_file.txt` via `binary_input_file`.
- Obligations (`ping_frame.ivy`, `ping_packet.ivy`, `ivy_ping_client_behavior.ivy`): packet = exactly 2 queued frames and `pkt.payload = queued_frames`; ping: generating ⇒ `f.data = ping_data`; `f.data.end = 4`; `¬ping_frame_pending`; sets both pending flags; pong (received): `current_time < 3000` (`enough_wait`), `f.data.end = 4`, `ping_frame_pending`; timestamp: generating sets `f.time := now_millis`, receiving computes latency; `require timestamp_frame_pending`; `ping_packet_event` generating ⇒ `src = client.ep ∧ dst = server.ep`; `client_send_event` advances through the request file by lines.
- Server test (`ping_server_test.ivy`, tester = client): exports `frame.ping.handle`, `frame.timestamp.handle`, `ping_packet_event`, `client_send_event`; `after init` opens the UDP socket and starts the timer. Receive path: `minip_net.recv` → `client.behavior` → deserialize → `recv_pong` → `f.handle()` per frame → `ping_packet_event` (inferred).
- Parameters: `client_addr = 0x0a000001`, `client_port = 4987`, `server_addr`, `server_port = 4443` (CLI `param=value`).
- Embedded C++: `ping_ser.ivy` (2 blocks), `ping_deser.ivy` (2), `ping_time.ivy` (2: ms↔µs), `ping_file.ivy` (7: file read via `PROOTPATH`/`IVY_INCLUDE_PATH`) — all runtime/serdes-layer, none in the protocol logic. Includes used: `order`, `collections`, `ip`, `serdes`, `deserializer`, `c_time`, `ping_*`.
- *(pending: explore-minip — `ip`/`c_time`/`udp` driver details, tester CLI, per-iteration output format, pass/fail markers.)*

### 3.5 minip IUT (`panther/plugins/services/iut/minip/ping_pong/`, PANTHER tree)
- C server/client (`src/<variant>/miniP_server.c` 115 LOC, `miniP_client.c` 83, `miniP.h` 20); binary `/opt/ping-pong/miniP_server`, UDP **4443** (`version_configs/<variant>.yaml`); variants: `functional`, `fail`/`flaky` (only `delay_fail.h`/`delay_flaky.h` + timestamp base differ → timing defects), `vulnerable` (`recv(... sizeof+20)`, `strcpy`, `printf(&buf.msg)` → memory-safety), `random` (server identical to functional).
- Experiment configs: `experiment-config/protocols/minip/{experiment_config_minip, experiment_config_docker_compose_minip, experiment_config_example_minimal_minip}.yaml` (service stanza shape: `implementation.{name,type}`, `protocol.{name,role,version,target}`, `ports`, `timeout`).

### 3.6 Verified API surface (first-hand, 2026-08-21, at the pinned revisions)
**lean-cvc5 @ ef0efbf** (`cvc5.lean`, toolchain v4.28.0; monad `Env α := EnvT BaseIO α`; `Env.runIO : Env α → IO α`, `Env.run : Env α → BaseIO (Except Error α)`): `TermManager.new : Env TermManager` · `Solver.new (tm) : Env Solver` · `SymbolManager.new (tm) : Env SymbolManager` · `InputParser.new (solver) (sm? := none) : Env InputParser` · `InputParser.setIncrementalStringInput …` / `appendIncrementalStringInput (input : String) : Env Unit` / `nextCommand : Env Command` / `nextTerm : Env Term` / `isDone : Env Bool` · `Command.invoke : Command → Solver → SymbolManager → Env String` · `SymbolManager.getDeclaredTerms : Env (Array Term)` / `getNamedTerms : Env (Array (Term × String))` · `Solver.setOption (k v : String)` / `setLogic` / `push (n : UInt32 := 1)` / `pop` / `resetAssertions` / `assertFormula : Term → Env Unit` / `checkSat` / `checkSatAssuming : Array Term → Env Result` / `getUnsatAssumptions : Env (Array Term)` / `getUnsatCore` / `getValue : Term → Env Term` / `getValues` · `Result.isSat/isUnsat/isUnknown` · `TermManager.mkBitVector (size : UInt32) (val : UInt64 …)` / `mkBitVectorSort` / `mkBoolean` / `mkIntegerOfString` / `mkConst (sort) (name)` / `mkTerm (kind) (children)` · `Term.eqTerm/andTerm/orTerm/notTerm/impTerm/iteTerm`, `Term.isBitVectorValue/isIntegerValue/isBooleanValue/isUInt64Value`, typed getters `Term.getBitVectorValue : Term → (base : UInt32) → Except Error String` (:1660), `getIntegerValue : Term → Except Error Int` (:1589), `getBooleanValue : Term → Except Error Bool` (:1649), `getUInt64Value` (:1583); `Solver.blockModelValues : Solver → Array Term → Env Unit` (:3368) · `Kind.{EQUAL, AND, OR, NOT, IMPLIES, ITE, APPLY_UF, ADD, SUB, LT, LEQ, BITVECTOR_ULT, BITVECTOR_ULE, BITVECTOR_ADD, BITVECTOR_EXTRACT, CONST_BITVECTOR, CONST_INTEGER, CONST_BOOLEAN}` · native lib: lakefile downloads prebuilt static `cvc5-1.3.2` from `abdoo8080/cvc5` releases for `{macOS,Linux,Win64}-{x86_64,arm64}`; `ffi/ffi.cpp` built with `-std=c++17 -stdlib=libc++`.

**lean-smt fork @ v4.28.0-for-veil-experimental:** `Smt.Translator.translateExpr (e : Expr) : TranslationM (Term × NameSet × FVarIdSet)` (`TranslationM := StateT TranslationM.State MetaM`; `State.uniqueFVarNames : HashMap FVarId String`) · `Smt.Translate.Query.generateQuery (hs : List Expr) (fvNames : HashMap FVarId String) : MetaM (List Command)` — declares fvars/consts via a dependency graph, defines non-theorem constants through their equation theorems, asserts Prop-typed hypotheses; `Nat` is encoded as `Int` plus `≥ 0` side assertions · `Command := setLogic | setOption | declareSort | defineSort | declare nm sort | defineFun | assert | checkSat | getModel | getProof | exit`; `Command.cmdsAsQuery : List Command → String` · `Smt.Term := literalT | symbolT | arrowT | appT | forallT | existsT | letT` (+ `toSexp`) · translators: Bool, Prop, Builtin, Nat, Int, Real, BitVec, String, UF, Quant — **no structure translator** → sampled-action arguments are flat scalars (port convention).

**Lean v4.28.0 `Std.Internal.IO.Async`:** `Async α := EAsync IO.Error α`; `Async.block : Async α → IO α`; `Async.toIO`; `EAsync.async/await/concurrently/race` · `UDP.Socket.mk : IO Socket` / `bind (addr : SocketAddress) : IO Unit` / `send (data : ByteArray) (addr : Option SocketAddress := none) : Async Unit` / `recv (size : UInt64) : Async (ByteArray × Option SocketAddress)` / `recvSelector (size) : Selector (ByteArray × Option SocketAddress)` / `getSockName : IO SocketAddress` · `Sleep.mk (ms : Std.Time.Millisecond.Offset) : Async Sleep` / `.wait : Async Unit` / `.selector : Selector Unit`; `Selector.sleep`; `sleep`; `Interval.mk (ms) : IO Interval` / `.tick` · `Selectable.case (selector : Selector β) (cont : β → Async α)`; `Selectable.one : Array (Selectable α) → Async α`; `Selectable.tryOne` · `Std.Net`: `IPv4Addr.ofParts (a b c d : UInt8)`, `SocketAddressV4 {addr, port : UInt16}`, `SocketAddress.v4`, `.port`, `.ipAddr` · `IO.monoMsNow : BaseIO Nat`.

**Veil @ 300c305e:** `VeilExecM m ρ σ α := ReaderT ρ (ExceptT ExId (StateT σ DivM)) α` (`ExId = Int`); `VeilM := NonDetT (VeilExecM …)`; `VeilMultiExecM κ ε ρ σ α`; `Veil.extractAllOutcomes (exec : VeilMultiExecM κ ℤ ρ σ Unit) (th : ρ) (st : σ) : List (ExecutionOutcome ℤ σ)`, `extractValidStates`, `extractAssertionFailures` (`Action/Extract.lean`) · generated names (`Module/Names.lean`): `State`, `Theory`, `Label` (one constructor per action, `Label.<action> args`), `ActionTag`, `Init`, `Next`, `NextAct`, `relationalTransitionSystem`, `enumerableTransitionSystem` — whose `tr th st` = `flatMap` over `Enumeration.allValues (Label)` of `extractAllOutcomes (<NextAct extracted> label) th st`, `initStates` via `extractValidStates` · `Module.procedures : Array ProcedureSpecification` (`info : ProcedureInfo := initializer | action name | procedure name`, `params`, `code`), `mod.actions`, `signature`, `assertions`, `declarationAllParams` · `AssertionSourceInfo {moduleName, procedureName, line, column}` via `extractAssertionSources (actx : AssertionEnvironment) (fileMap)` (maps `ExId` → source location) · `ExecutionOutcome := success st | assertionFailure err st | divergence` · `#model_check … (parallelCfg := …)` with interpreted and compiled modes (`elabModelCheckCompiledMode`, `isModelCheckCompileMode`) · `sat trace` (`Symbolic/TraceLang.lean`) builds its VC from `assembledRTS`, `labelTypeName ++ actionName`, `mod.actions`, `declarationAllParams` and discharges it through `Verifier.vcManager` at elaboration time.

## 4. Architecture

**D16 — SMT bridge: A. template emission via lean-smt at elaboration time, runtime parsing by cvc5** (fallback: add a parser binding to lean-cvc5 in the fork; last resort: reified term AST, approach B).

### 4.1 Components (fork `panther-veil`, new namespace `Panther/`, `lean_lib Panther` + `lean_exe panther_veil_minip` in the root `lakefile.lean`)
| Module | Responsibility | Depends on |
|---|---|---|
| `Panther/Nct/Elab/GenTester.lean` | `#gen_tester`: per exported action, lean-smt translation of `tr th st (label args) st'` with state/args/post-state as free constants → emits template string, symbol table, action registry + value decoders | Veil module representation (`Module/Representation`, `assembledRTS`, label ctors), lean-smt translator |
| `Panther/Nct/Smt/Session.lean` | lean-cvc5 wrapper: options (`incremental`, `produce-models`, `produce-unsat-assumptions`, `seed`), template parse, push/pop, assert, checkSatAssuming, getUnsatAssumptions, getValue | lean-cvc5 @ ef0efbf |
| `Panther/Nct/Sampler.lean` | Ivy `randomize`/`solve` port: uniform proposals per sort as assumption literals; relax random core member; empty core ⇒ disabled | Session, registry |
| `Panther/Nct/Scheduler.lean` | weighted random action choice, iteration bound, `_generating` | Sampler |
| `Panther/Nct/Oracle.lean` | execute label on concrete state via Veil executable semantics; `success` → advance; `assertionFailure` on received msg → IUT violation; on sampled label → sampler bug (abort) | Veil `ExecutionOutcome`, concrete state |
| `Panther/Nct/Enumerate.lean` | enumeration oracle (sampled label ∈ enabled set) + throughput baseline | Veil concrete enumerator |
| `Panther/Nct/Runtime/{Udp,Timer,Loop}.lean` | sole `Std.Internal.UV` user; bind/send/recv; monotonic ms clock; solving as a yielding task | Lean v4.28.0 core |
| `Panther/Nct/Serdes.lean` | `Ser`/`Deser` over `ByteArray`; total deserializers (`Except`); Plausible round-trip | Plausible |
| `Panther/Nct/Trace.lean` | `< action(args)` / `> event(args)` lines, JSON log (Veil `Trace`/`Step`), verdict + exit codes | Veil `Trace` |
| `Panther/Protocols/Minip/Spec.lean` | `veil module Minip` mirroring `ping_server_test.ivy` exports; `#gen_state`/`#gen_spec`/`#gen_tester` | Veil DSL |
| `Panther/Protocols/Minip/{Serdes,Shim,Main}.lean` | 14-byte codec; client shim (addresses, timer, send-after-event); CLI (`seed`, `iterations`, addrs/ports, log paths) | above |
| `PantherTest/` | `#guard_msgs`-style unit tests, `lake build PantherTest` | — |
| root `__init__.py`, `panther_veil.py`, `config_schema.py`, `Dockerfile`, `templates/minip/*.jinja`, `scripts/measure/` | PANTHER plugin glue (1:1 panther_ivy); measurement scripts | PANTHER core mixins |

PANTHER side (lean-tester worktree): `.gitmodules` + submodule mount; `experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`; new IUT mutants (`src/<mutant>/`, `version_configs/<mutant>.yaml`); plugin unit tests under `tests/`.

Upstream policy: periodic merge of `verse-lab/veil` main; footprint additive except `lakefile.lean` lines and the root `Dockerfile` override (ours wins).

### 4.2 Data flow (amended after adversarial review — see §8)
- **Startup:** CLI (`seed`, `iterations`, `server_addr`/`server_port`, `client_addr`/`client_port`, `timeout_ms`, `log_dir`) → `mkStdGen seed` → one `cvc5.TermManager`; **per exported action** one `Solver` + `SymbolManager` + `InputParser` (options before parsing: `incremental=true`, `produce-models=true`, `produce-unsat-assumptions=true`, `seed=<seed>`), each parsing that action's template once (C5: one `set-logic` per solver, no duplicate declarations) → bind UDP `client_addr:client_port` → `after_init` executed concretely (single Veil `after_init`, assignments in Ivy's dependency order) → spawn the **receive task** (`Async.async`: loop `sock.recv 2048` → push `(bytes, from, monoMs)` into a `Std.Channel`) → JSON run header.
- **Main loop (Ivy parity, `ivy_to_cpp.py:7828-7900`):** `total := Σ weights (1.0 per exported action) + 5.0`; draw `r ∈ [0,total)`: if `r < Σw` pick an action by weight and sample it; a disabled action (empty core) is **redrawn immediately and does not count** (Ivy `cycle--`); otherwise wait ≤5 ms via `Selectable.one #[Channel.recvSelector → replay, Selector.sleep 5 → continue]` (C6: no `recvSelector`+`Sleep` mix). Each generated event and each processed datagram counts one iteration; after `iterations` → `finalize` → exit 0. **No deadlock verdict** (waiting for the pong *is* the disabled state, 1–5 s with the functional IUT); the only exit-3 path is the wall-clock `timeout_ms`.
- **Sampler (per action solver):** `push`; assert equalities binding the template's pre-state symbols to the concrete state (only fields the template references; DA-9) and the runtime-supplied parameters (`generating := true`, `now_ms := monoMs`); per free argument `xᵢ` draw `vᵢ` uniformly by sort (`BitVec k`: `randNat 0 (2^k-1)`; `Bool`; enum index), create a fresh `bᵢ : Bool` selector and assert `bᵢ ⇒ xᵢ = vᵢ`; `checkSatAssuming #[b₁…bₙ]`; unsat ⇒ `getUnsatAssumptions`, drop one uniformly at random, retry; empty core ⇒ disabled; sat ⇒ `getValue xᵢ` → decode (`isBitVectorValue`/`isBooleanValue`) → `pop`.
- **Execute-before-send (Ivy parity — Ivy runs the `ext:` body with requires demoted to assumptions and exits 1 on failure, `ivy_isolate.py:1460-1505`, `ivy_to_cpp.py:7093-7141`):** `Veil.Extract.extractAllOutcomes (Minip.NextAct.extracted … (Label.act true now_ms args)) th st`; no `success` outcome ⇒ tester bug, exit 2 with diagnostics; else commit the success post-state (log if several).
- **Send:** serialize (14 bytes) → per-send round-trip re-check `Deser.decode (Ser.encode p) = .ok p` (F7) → `sock.send bytes (some server)` → log `< act(args)`.
- **Receive replay (Ivy parity incl. frame-tag dispatch, `ping_deser.ivy:82-101`, `ping_endpoint.ivy:57-60`):** datagram → total deserializer (`.error` ⇒ `malformed_wire` verdict + hexdump, exit 1) → frames in wire order dispatched **by tag**: `0x01 → frame_ping_handle false now data`, `0x02 → frame_pong_handle false now data`, `0x03 → frame_timestamp_handle false now time` → then `ping_packet_event false now src dst …`; each via `extractAllOutcomes`; `assertionFailure exId st` ⇒ `spec_violation` with `AssertionSourceInfo` (exit 1); else commit; log `> event(args)`.
- **Clock (Ivy parity, `c_time_wrapper.ivy:300-318`):** `now_ms` is a runtime-supplied action parameter; `last_bp_ms` is state updated inside the ping/pong handlers (`current_time := now_ms - last_bp_ms; last_bp_ms := now_ms`), reproducing `now_millis_last_bp` (window runs from the previous breakpoint, not from start).
- **Artifacts:** `tester.log` (event lines), `trace.json` (`verdict`, `exit_code`, `reason`, `seed`, `iterations_done`, Veil `Trace` JSON), `metrics.json` (solver calls, per-query latency histogram, relax counts, wall-clock per counted event).
- **Port-time modelling rule:** the SMT-visible state and action arguments are **scalars only** (`BitVec k`, `Bool`, enums; never `Nat`, `UInt8`, `Option`, structures — C2/C4); protocol-bounded collections become fixed scalar fields (minip: `queued_ping_present/queued_ping_data`, `queued_ts_present/queued_ts_time`); structures exist only in the serdes/shim layer. Each choice goes in the port diary.
### 4.3 Error handling
Rule: nothing the IUT sends can crash the tester; nothing the tester gets wrong internally can be mistaken for an IUT bug.
- **Verdicts (IUT side):** `malformed_wire` (total deserializer rejects; hexdump) — exit 1; `spec_violation` (failed `require` on replay: `AssertionSourceInfo` of the assertion id, pre-state, message, full trace) — exit 1; `timeout` (CLI `timeout_ms`, set ≥ IUT `TIMEOUT` + margin; state dump) — exit 3. **No deadlock verdict** (F3: Ivy has none; disabled-while-waiting is normal). IUT silence alone is not a violation; an IUT crash shows as `timeout` + PANTHER container exit status.
- **PANTHER-facing contract (I6):** PANTHER never consumes exit codes (only 124/137 are special-cased); the verdict is read from `trace.json` under `/app/logs/…`, listed in `get_output_patterns()`, and `analyze_outputs()` returns `{"passed": bool, "success": bool, "verdict": str, …}`.
- **Tester bugs (exit 2, never retried silently):** solver-session errors (unsupported option, template parse failure → startup failure with template text + solver message); undecodable `getValue` result; sampler-soundness mismatch (solver sat, concrete execution `assertionFailure`); socket bind errors; CLI usage errors.
- **Elaboration-time (compile errors):** `#gen_tester` requires `#gen_spec` first (`throwIfSpecNotFinalized` pattern); rejects exported actions whose precondition lean-smt cannot translate, naming the construct (→ port diary gap); refuses zero exported actions.
- **Resource limits:** per-query cvc5 time limit → `unknown` treated as disabled-for-this-attempt + metric; iteration cap + global timeout from CLI/PANTHER config.
- **Reporting:** every verdict twice — `tester.log` (human) and `trace.json` (`verdict`, `exit_code`, `reason`, `seed`, Veil `Trace` JSON); PANTHER `analyze_outputs` parses the JSON, not log text. Reproducible from `seed` (PRNG + cvc5 seeded); replay mode out of scope.
- **Build-time flakiness:** lean-cvc5 sporadic native build failure (upstream-documented `rm -rf .lake/packages/cvc5 && lake build`) and `lake exe cache get` hiccups → one scripted retry in the Dockerfile.
### 4.4 Testing & measurement
- **Unit/property (`lake build PantherTest`):** sampler on a toy module (`action step (x : BitVec 4) { require x > 3 ∧ x ≠ 7 }`): samples satisfy precondition under execution; all enabled values appear; disabled ⇒ empty-core path; seed determinism. `#gen_tester`: `#guard_msgs` SMT-LIB snapshots; rejection of untranslatable precondition. Serdes: Plausible round-trip + golden vectors from `miniP.h` (14 bytes, byte-reversed timestamp) + truncated/garbage ⇒ `.error`. Oracle: canned sequences (pong-before-ping ⇒ `spec_violation` on `ping_frame_pending`; pong after 3000 ms ⇒ `enough_wait`). Enumeration cross-check: sampled ⊆ enabled over random states. Runtime: UDP loopback echo; timer monotonicity.
- **Integration:** Lean-scripted fake minip server in `PantherTest` (functional + each mutant) on loopback, CI without Docker; real: `panther_veil` image + `experiment_config_panther_veil_minip.yaml` vs `ping_pong` `functional` ⇒ PASS with `trace.json` parsed by `analyze_outputs`. PANTHER `tests/`: config schema, rendered run command, output analysis on fixture `trace.json`s (mirror panther_ivy tests).
- **Baseline — repaired and validated first (M0 gate; I5, F-1):** the shipped Ivy minip tester is very likely vacuous (`ping_data = "ping\n"` (5 B) vs `require f.data = ping_data ∧ f.data.end = 4` ⇒ generation UNSAT ⇒ no ping ever sent; `minip_net`/`pingd`/`net` undefined outside `apt/`; `version_configs/minip/*.yaml` hard-code `0x7F000001`; templates redirect stdout to an uncollected `testers.log`; `_shared.py` recognises only `assumption_failed`, not `assertion_failed`). Baseline is valid only once Ivy demonstrably emits ≥1 ping and processes ≥1 pong, with the verdict read from raw stdout + exit code. Iterations: Ivy's `test_iters` = `internal_iterations_per_test` (compile-time) counts generated events **and** processed datagrams (I1); Ivy prints no timestamps — the harness timestamps stdout lines (`stdbuf -oL`). ARM: `z3_source: pip` per service + `docker.target_platform`; buildx prefers `Dockerfile.buildkit`.
- **Gate 1 (solver-side, I7):** primary metrics = solver calls/s, per-query latency distribution, relax-loop counts, and wall-clock per counted event, both testers against a **zero-delay IUT variant** (`fast`: `MIN_DELAY=0`, with the `(TIMEOUT-MIN_DELAY-SAFETY)*1001` divide-by-zero fixed) so the IUT's 1–2 s `sleep` does not dominate; threshold ≥ 0.3× Ivy on wall-clock per event; state-scaling probe (synthetic module, N ∈ {0,10,100,1000} extra bound fields → latency vs N, DA-9).
- **Gate 2 (smoke):** per-field histograms + entropy vs Ivy over the same seeds; measured on the toy module + action-choice sequence (minip fields mostly spec-determined; DA-8).
- **Gate 3 (pre-registered per-mutant expected-class table, I2/F4):** detection class ∈ {`spec_violation(<assertion>)`, `malformed_wire`, `crash`, `none`} read from each tester's own stdout + exit code (Ivy: `assumption_failed`/`assertion_failed` + exit 1; abort = 134), never from PANTHER's verdict. m1 pong typed 0x01 → Ivy dispatches to `frame.ping.handle` ⇒ `spec_violation(¬ping_frame_pending)` / ours same assertion; m2a garbage 4th data byte → `none`/`none` (control: neither spec checks pong data on receive); m2b truncated 13-byte datagram → Ivy `deser_err` (hexdump + non-zero exit: `exit(1)` from the deserializer's catch site or SIGABRT 134 if uncaught — record the observed code; class `crash`) / ours `malformed_wire`; m3 timestamp frame omitted (5-byte datagram) → Ivy `crash` (same mechanism) / ours `malformed_wire`; m4 second pong in a separate datagram → `spec_violation(ping_frame_pending)` both; m5 unsolicited pong *after* the first exchange → `spec_violation(ping_frame_pending)` both (racy → 5 seeds); m6 `fail` (4–5 s) → `spec_violation(enough_wait)` both; m7 `flaky` (0–2 s) → `none`/`none` control; m8 new `slow` (3–4 s) → `spec_violation(enough_wait)` both. `vulnerable` excluded (unreachable under the shipped request file). Matrix: mutant × tester × seed → observed class (must equal expected) + iteration-of-detection. PANTHER-side fixes required first: `fail`/`flaky` `#include "delay_fail.h"/"delay_flaky.h"` point at non-existent files (only `delay.h` is ADDed) → they do not compile; new versions must be listed in `minip.py` `register_protocol(versions=[…])`; plain `Dockerfile` builds `src/${VERSION}/`, `Dockerfile.buildkit` compiles nothing; server must bind the service IP, not `-i 127.0.0.1`.
- **Gate 4 (smoke):** `cloc` of `Panther/` + root Python.
- **Checkpoint-2 evidence:** port diary (construct map + gaps), `#gen_tester` translation coverage, Veil internals touched/patched.
- **Memo:** `docs/superpowers/specs/<date>-nct-lean4-spike-memo.md` (PANTHER repo, `git add -f`): tables + go/no-go.

### 4.5 Port conventions (minip first; reused by every later port — recorded in the port diary)
- **D17 (amended, F2) — `_generating` and the clock are explicit action parameters, not state:** every exported/replayed action has leading parameters `(generating : Bool) (now_ms : BitVec 64)`. The sampler binds `generating = true, now_ms = monoMs` as template equalities; replay passes `false` and the receive timestamp. The transition system stays closed (no field the RTS never writes), so `#model_check`, invariants and the later sampler/oracle-soundness theorems see the real object. Bodies keep Ivy's shape: `if generating then require A else require B`.
- **Monitors — inline in Ivy's order (F1, `ivy_parser.py:1881-1889`, `ivy_isolate.py:1939-1961`):** `around` = a `before` + an `after`; **all** `before`/around-prefix bodies run in declaration (include) order, then the base body, then **all** `after`/around-suffix bodies in declaration order. Network side effects in `after` monitors (shim `net.send`) move to the runtime shim after a `success` outcome. The nine Ivy `after init` blocks become one `after_init` whose assignments follow their dependency order (`client.ep` before `ping_server_test`'s socket open). A monitor on an action called from several sites is inlined once in that action (Ivy compiles an `ext:` and an internal version; ours is one action with the `generating` parameter).
- **Exported (sampled) actions for the minip client tester** (`ping_server_test.ivy`): `frame_ping_handle (generating) (now_ms) (data : BitVec 32)`, `frame_timestamp_handle (generating) (now_ms) (time : BitVec 64)`, `ping_packet_event (generating) (now_ms) (src dst : BitVec 48 /* addr‖port */) (ping_data : BitVec 32) (ts_time : BitVec 64)`, `client_send_event (generating) (now_ms) (src dst : BitVec 48) (end_ : BitVec 16)`; `finalize`. `frame_pong_handle` is a Veil `action` too but not in `#gen_tester [list]`. Replay dispatches by frame tag (0x01/0x02/0x03) then `ping_packet_event`, all with `generating = false`. **No `Nat`/`UInt8`/structure/`Option` parameters** (C2/C4: lean-smt has no translators; `Label` derives `Enumeration` at `#gen_spec`).
- **Queue (diary #1):** `queued_frames : frame.arr` + `require num_queued_frames = 2` → scalar fields `queued_ping_present : Bool`, `queued_ping_data : BitVec 32`, `queued_ts_present : Bool`, `queued_ts_time : BitVec 64`; `require pkt.payload = queued_frames` → `require queued_ping_present ∧ queued_ping_data = ping_data ∧ queued_ts_present ∧ queued_ts_time = ts_time`.
- **Data (diary #2):** 4-byte `stream_data` → `BitVec 32`; `milliseconds` → `BitVec 64`; `byte` → `BitVec 8`. The shipped request file yields `ping_data = "ping\n"` (5 B) — the port fixes `ping_data := 0x70696e67` ("ping"); the Ivy baseline repair trims the newline so both testers send the same 4 bytes.
- **Clock (diary #3, F4):** `individual last_bp_ms : BitVec 64`, `current_time : BitVec 64`; in `frame_ping_handle`/`frame_pong_handle`: `current_time := now_ms - last_bp_ms; last_bp_ms := now_ms` (= `now_millis_last_bp`); pong when `¬generating` requires `current_time < 3000`; timestamp frame when generating requires `time = now_ms`.
- **Loops (diary #4):** Veil has no `while`; `client_send_event`'s line scan is not needed once `ping_data` is the fixed 4-byte word: the action keeps Ivy's requires (`src = client_ep ∧ dst = server_ep ∧ ping_length = ping_packet_end ∧ ping_length < end_ ∧ end_ ≤ request_len`) and sets `ping_packet_end := end_`, `ping_packet_finished := true`; `request_len : BitVec 16` immutable (= 4).
- **Endpoints:** `src`/`dst` as `BitVec 48` (addr ‖ port, `BitVec.append`); `client_ep`/`server_ep` as `immutable individual`s filled from the CLI (theory); the shim converts to `SocketAddressV4`.
- **Imports (`import action show_*`)** → `Trace` logging. **`tls_api.id` / `set_tls_id`** → dropped (diary #5). **`binary_input_file`** → dropped; `ping_data` constant (diary #6).
- **Template formula (C1):** enabledness without post-state symbols: `¬ act.ext.wp (fun _ => True) (fun _ _ _ => False) th st` over fvars for theory, state fields, and the action's parameters — what `#gen_tester` hands to the `veil_bmc` prefix (`veil_simp only [nextSimp]`, `↓existsQuantifierSimpGuarded`, `veil_intros`, `veil_destruct`, `veil_simp only [smtSimp]`) and then to `Smt.Preprocess.applySteps` + `Smt.prepareSmtQuery`. `#gen_tester` rejects templates containing `forall`/`exists` or any `.sort` fallback (C2).
- **Executables (C3):** created only by `#model_check`'s private `ensureExecutableModelCheckerDefinitions` → `#gen_tester` calls the public `Veil.Extract.runGenExtractCommand mod` + `Extract.Module.assembleEnumerableTransitionSystem` itself; names: `Minip.NextAct.extracted Minip.Theory (Minip.State Minip.FieldConcreteType) : Minip.Label → VeilMultiExecM Std.Format Int ρ σ Unit`, `Minip.<act>.ext`, `.ext.tr`, `.ext.wp`; extractor `Veil.Extract.extractAllOutcomes`. Enumeration oracle (D7) runs on the toy module only (C4).

## 5. Milestones and gates (no calendar — D6)

| M | Milestone | Exit gate |
|---|-----------|-----------|
| M0 | **Bootstrap + two probes + baseline repair** — fork builds on v4.28.0 (`lake exe cache get`; `lake build Panther panther_veil_minip PantherTest`, not bare `lake build`, C7); `Panther/` lib, `PantherTest`, `lean_exe` skeleton; lakefile `skipWidget` config so the tester image needs no Node (C7); `.dockerignore`; CI; submodule mounted in PANTHER, `panther plugins list` shows `panther_veil`. **Probe A (C4):** a 3-line `#gen_spec` test with a `Nat`-parameter action to settle the `Enumeration` deriving question empirically. **Probe B / baseline repair (I5, F-1):** the Ivy minip tester must emit ≥1 ping and process ≥1 pong (`minip_locale`/`minip_net`, trimmed `ping_data`, `@{…}` address placeholders, stdout not redirected, `assertion_failed` recognised) — local 4-s `ivyc` typecheck gate then one Docker run | green builds; plugin discovered; Probe A answered; Ivy baseline demonstrably exchanging ping/pong |
| M1 | **Solver sessions + sampler on a toy module** — `Smt/Session.lean` (one `Solver` per action over one `TermManager`; parse template; `checkSatAssuming`; `getUnsatAssumptions`; `getValue`); `Sampler.lean`; toy module with a *hand-written* template | sampler unit tests green; first latency numbers |
| M2 | **`#gen_tester` template emission** — per exported action: `¬ act.ext.wp ⊤ ⊥ th st` goal → `veil_bmc` tactic prefix via `Lean.Elab.Tactic.run` → `Smt.Preprocess.applySteps` → `Smt.prepareSmtQuery` → strip `set-logic`, emit template + symbol table + decoders; also invokes `Veil.Extract.runGenExtractCommand`; generated template for the toy module ≡ hand-written (snapshot); rejection tests (quantifier/`.sort`/`Option`). **Internal checkpoint:** if the tactic-prefix route does not yield a toy template within two working sessions, switch to channel capture (`Smt.initAsyncState … (sendQuery := true)`), then to approach B | generated templates drive the sampler with identical results |
| M3 | **Oracle + trace + toy enumeration** — `Oracle.lean` over `Veil.Extract.extractAllOutcomes`; `AssertionSourceInfo` mapping; `Trace.lean`; `Enumerate.lean` on the toy module only | canned sequences ⇒ expected verdicts; toy: sampled ⊆ enabled |
| M4a | **Minip spec port** — `veil module Minip` (scalar state, `generating`/`now_ms` parameters, Ivy monitor order, single `after_init`); `#gen_spec`; `#model_check { } { }` tiny instance; port diary | `#gen_spec` + `#model_check` green; diary entries #1–#6 recorded |
| M4b | **Minip templates + serdes + shim** — `#gen_tester` on Minip; 14-byte codec with golden vectors + Plausible; shim (addresses, tag dispatch, per-send round-trip re-check) | templates for all four exported actions; **mid-point checkpoint**: sampler produces legal minip packets in-process |
| M5 | **Runtime + CLI + loopback integration** — `Runtime/{Udp,Timer,Loop}` (receive task + `Std.Channel`, `Selector.sleep 5`), `Main.lean`, fake minip server in `PantherTest`, all mutants on loopback | loopback PASS on functional; expected class on m1–m8 |
| M6 | **PANTHER glue + Docker + experiment** — root Python (`panther_veil.py`, `config_schema.py`, `version_configs/minip/`, `templates/minip/`, `Dockerfile` + `.dockerignore`), experiment YAML, IUT mutants (`fail`/`flaky` include fix, `fast`, `slow`, m1–m5 sources + yaml + `minip.py` registry, plain-Dockerfile path, service-IP bind), `_shared.py` `assertion_failed` fix (panther_ivy), PANTHER-side tests | `panther run` `panther_veil` vs `ping_pong functional` ⇒ PASS with `trace.json` analysed |
| M7 | **Baseline + measurements + memo** — Ivy baseline runs on the repaired tester; `scripts/measure/`; gates 1–4 (solver-side metrics, class table); state-scaling probe; memo; go/no-go | memo delivered |

Dependencies: M2 ← M1; M3 independent of M1/M2; M4a after M0 (Probe A result fixes the parameter sorts); M4b ← M2 + M3 + M4a; M5 ← M4b; M6 Python side may start after M0, its gate needs M5; M7 ← M6 + repaired baseline (M0 Probe B).

## 6. Measurement protocol *(draft)*

*(pending)*

## 7. Research status
The background explorer/researcher agents ended without delivering; every load-bearing fact was then verified first-hand (§3.6) and the PANTHER contract read directly (§3.3 + §8 I6). Remaining items to verify *by execution* at M0/M1 (not by reading): `Enumeration` deriving on `Nat` parameters (Probe A); `cvc5 seed` option name via `Solver.getOptionNames`; the exact post-`veil_destruct` shape of the toy template.

## 8. Adversarial review (2026-08-21, three independent blocking reviewers) — findings and dispositions
| # | Finding (severity) | Disposition | Where |
|---|---|---|---|
| AR-1 | Ivy minip baseline likely vacuous/unrunnable: 5-byte `ping_data` vs `.end = 4` (UNSAT), undefined `minip_net`/`pingd`, loopback addresses, uncollected stdout, `assertion_failed` not recognised (CRITICAL) | **Accepted.** Baseline repair + validation is an M0 exit gate; comparative gates are valid only after Ivy exchanges ping/pong | §4.4, §5 M0, M6 |
| AR-2 | Scheduler: weighted + 5.0 idle weight, immediate redraw, no deadlock verdict; waiting = disabled (MAJOR) | **Accepted.** Deadlock verdict removed; exit 3 = wall-clock only; Ivy's draw rule mirrored | §4.2, §4.3 |
| AR-3 | `current_time < 3000` measured from the previous breakpoint (`now_millis_last_bp`), not from start; monotonic `now_ms` would flag the functional IUT (MAJOR) | **Accepted.** `last_bp_ms` state + `now_ms` parameter | §4.2, §4.5 |
| AR-4 | Replay must dispatch frames by tag (0x01-typed pong goes to the ping handler) (MAJOR) | **Accepted.** | §4.2 |
| AR-5 | Monitor weaving order: all prefixes (decl order) → body → all suffixes; nine `after init` blocks (MAJOR) | **Accepted.** | §4.5 |
| AR-6 | `generating` as a never-written state field leaves the RTS open (formal object changed) (MAJOR) | **Accepted.** `generating`/`now_ms` become action parameters (D17 amended) | §4.5 |
| AR-7 | lean-smt: no `Option`/structure/`UInt8` translators; `S.mk` equalities unsound; quantifier injection (MAJOR) | **Accepted.** Scalar-only SMT-visible state/args; `#gen_tester` rejects quantifiers/`.sort` | §4.2, §4.5 |
| AR-8 | `Label` derives `Enumeration` at `#gen_spec` → `Nat` args likely fail; enumeration oracle infeasible on real module (MAJOR) | **Accepted.** `BitVec`/`Bool`/enum args only; Probe A at M0; enumeration oracle on toy module only | §4.5, §5 |
| AR-9 | Executable defs created only by `#model_check`; names `NextAct.extracted`, `Veil.Extract.extractAllOutcomes` (MAJOR) | **Accepted.** `#gen_tester` invokes `runGenExtractCommand`; names corrected | §3.6, §4.5 |
| AR-10 | Template pipeline = `veil_bmc` prefix + `Smt.Preprocess.applySteps` + `Smt.prepareSmtQuery`; enabledness `¬ act.ext.wp ⊤ ⊥ th st` (CONFIRMED, sharpens M2) | **Accepted.** | §4.5, §5 M2 |
| AR-11 | One `set-logic` per solver; duplicate declarations across templates error (MAJOR) | **Accepted.** One `Solver` per action over one `TermManager` | §4.2 |
| AR-12 | `recvSelector` + `Sleep` selection disabled upstream for nondeterminism (MAJOR) | **Accepted.** Receive task + `Std.Channel` + `Selector.sleep` | §4.2 |
| AR-13 | Widget `needs` drags npm into builds; use targeted `lake build` (MINOR) | **Accepted.** `skipWidget` lakefile config; explicit targets | §5 M0 |
| AR-14 | Gate 3 "identical detection" ill-defined; `fail`/`flaky` don't compile (missing `delay_*.h`); m7 vacuous; m5 racy; m3 is 5 bytes; PANTHER ignores exit codes (MAJOR) | **Accepted.** Pre-registered class table; controls; `slow` variant; include fix; `trace.json` contract | §4.4, §4.3 |
| AR-15 | Gate 1 measures the IUT's sleep; Ivy has no timestamps; `iters` counts datagrams too (MAJOR) | **Accepted.** Zero-delay `fast` variant; solver-side metrics; harness-side timestamps | §4.4 |
| AR-16 | Fork root also needs `version_configs/minip/`, `.dockerignore`; ~100 KB pre-release internals on the merge surface (MAJOR) | **Accepted.** Added; upstream pinned to a SHA with a sync checklist (rebuild `PantherTest`) | §4.1, §5 |
| AR-17 | Serdes drift not caught by execute-before-send (MINOR) | **Accepted.** Per-send round-trip re-check + Plausible; theorem later | §4.2 |
| AR-18 | D11's QUIC Initial-flight checkpoint is ≈7–9k LOC, needs a canned ClientHello, cannot decrypt Handshake packets, `_finalize` unsatisfiable Initial-only; contradicts feasibility §9/§5 (MAJOR, post-spike) | **Recorded, not changed** (user decision D11). Plan flags it as the largest post-spike risk; "reinstate a CoAP slice" stays the documented fallback | §2 D11 |
| AR-19 | M2 and M4 most likely to balloon for a solo reviewer (MAJOR) | **Accepted.** M2 internal checkpoint with two fallbacks; M4 split into M4a/M4b | §5 |

---

# Part II — Implementation tasks

Shell variables used below (set them in every session):
```bash
export PANTHER=/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/.claude/worktrees/lean-tester
export FORK=$PANTHER/panther/plugins/services/testers/panther_veil
export IVY=/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/panther/plugins/services/testers/panther_ivy
export PATH="$HOME/.elan/bin:$PATH"
```

## A. File structure

| Path | Responsibility |
|---|---|
| `$FORK/lakefile.lean` (modify) | `skipWidget` config on `lean_lib Veil`; `lean_lib Panther`, `lean_lib PantherTest`, `lean_exe panther_veil_minip` |
| `$FORK/Panther.lean`, `$FORK/PantherTest.lean` | library roots (import lists) |
| `$FORK/Panther/Nct/Types.lean` | `ArgSort`, `Value`, `ArgSpec`, `ActionTemplate`, `NctModule` — the contract between `#gen_tester` and the runtime |
| `$FORK/Panther/Nct/Smt/Session.lean` | one cvc5 `Solver` per action over a shared `TermManager`: parse template, symbols, push/pop, checkSatAssuming, cores, values |
| `$FORK/Panther/Nct/Sampler.lean` | Ivy `randomize`/`solve` port |
| `$FORK/Panther/Nct/Scheduler.lean` | Ivy weighted draw with +5.0 idle weight |
| `$FORK/Panther/Nct/Oracle.lean` | run a label on the concrete state via `NctModule.exec` |
| `$FORK/Panther/Nct/Enumerate.lean` | enabled-set check over an explicit candidate list (toy module) |
| `$FORK/Panther/Nct/Trace.lean` | event lines, `trace.json`, `metrics.json`, verdicts/exit codes |
| `$FORK/Panther/Nct/Serdes.lean` | `Ser`/`Deser` classes over `ByteArray`, big-endian helpers |
| `$FORK/Panther/Nct/Runtime/Udp.lean`, `Loop.lean` | libuv UDP wrapper + receive task + main loop |
| `$FORK/Panther/Nct/Elab/GenTester.lean` | `#gen_tester [actions]` command |
| `$FORK/Panther/Protocols/Minip/{Spec,Serdes,Shim,Main}.lean` | the minip port, codec, shim, CLI |
| `$FORK/PantherTest/*.lean` | `#guard_msgs`-style tests (Probe, Toy, Session, Sampler, GenTester, Oracle, Serdes, FakeServer, Loopback) |
| `$FORK/docs/panther/port-diary.md` | the port diary (D10) |
| `$FORK/__init__.py`, `config_schema.py`, `panther_veil.py`, `templates/minip/*.jinja`, `version_configs/minip/v0.yaml`, `Dockerfile`, `.dockerignore`, `.github/workflows/panther.yml`, `scripts/measure/*.py` | PANTHER plugin glue, image, CI, measurements |
| `$PANTHER/.gitmodules` (+ submodule) | mount |
| `$PANTHER/experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`, `experiment_config_panther_ivy_minip.yaml` | experiments |
| `$PANTHER/panther/plugins/services/iut/minip/ping_pong/{src/<variant>/,version_configs/<variant>.yaml}`, `$PANTHER/panther/plugins/protocols/client_server/minip/minip.py` | IUT variants + registry |
| `$PANTHER/tests/unit/test_plugins/test_services/test_panther_veil_{config,manager}.py` | PANTHER-side tests |
| `$IVY` (branch `fix/minip-baseline`) | Ivy baseline repair (T0.6) |

## B. Tasks

### Task T0.1: Mount the fork as the `panther_veil` submodule and prepare the branch

**Files:** Modify `$PANTHER/.gitmodules`; create submodule dir `$FORK`.

- [ ] **Step 1: Add the submodule**
```bash
cd $PANTHER && git submodule add https://github.com/ElNiak/panther-veil.git panther/plugins/services/testers/panther_veil
```
Expected: `.gitmodules` gains a `[submodule "panther/plugins/services/testers/panther_veil"]` entry; `git status` lists the new submodule.
- [ ] **Step 2: Branch and pin upstream**
```bash
cd $FORK && git checkout -b feat/spike && git remote add upstream https://github.com/verse-lab/veil.git && git rev-parse --short HEAD
```
Expected: `300c305e`.
- [ ] **Step 3: Toolchain + Mathlib cache**
```bash
cd $FORK && lean --version && lake exe cache get
```
Expected: `Lean (version 4.28.0, …)` (elan resolves `lean-toolchain`); cache download completes.
- [ ] **Step 4: Commit the mount in PANTHER**
```bash
cd $PANTHER && git add .gitmodules panther/plugins/services/testers/panther_veil && git commit -m "chore(submodule): mount panther_veil tester fork (ElNiak/panther-veil @ 300c305e)"
```

### Task T0.2: Lakefile targets, `skipWidget`, `.dockerignore`

**Files:** Modify `$FORK/lakefile.lean`; create `$FORK/Panther.lean`, `$FORK/PantherTest.lean`, `$FORK/.dockerignore`.

- [ ] **Step 1: Locate the widget dependency**
```bash
cd $FORK && grep -n "widgetJsAll\|lean_lib Veil\|needs" lakefile.lean
```
Expected: a `lean_lib Veil` block containing `needs := #[widgetJsAll]`.
- [ ] **Step 2: Make the widget build conditional — by vendoring the bundle, not by dropping it.** `Veil/Core/UI/Trace/TraceDisplay.lean:24` and `Veil/Core/UI/Widget/RefreshComponent.lean:123` `include_str` files under `.lake/build/js/` at *compile time*, so every `veil module` needs the npm output even when the target is skipped. List them: `grep -rn "include_str" $FORK/Veil | grep '\.js'` (expected: two files). Once, on a machine with Node ≥ 20 (`nvm install 24`), run `lake build widgetJsAll` and copy the outputs: `mkdir -p $FORK/vendor/widget && cp $FORK/.lake/build/js/*.js $FORK/vendor/widget/`. Then in `lakefile.lean` add, before `lean_lib Veil`:
```lean
/-- Offline substitute for `widgetJsAll`: copies the committed, prebuilt widget bundle so the
`include_str` in `Veil/Core/UI/**` resolves without Node. Refresh `vendor/widget/` whenever
`widget/src` changes upstream (run `lake build widgetJsAll` on a machine with Node, copy). -/
target widgetJsVendored pkg : Unit := Job.async do
  let dst := pkg.buildDir / "js"
  IO.FS.createDirAll dst
  for f in (← (pkg.dir / "vendor" / "widget").readDir) do
    IO.FS.copyFile f.path (dst / f.fileName)
```
and replace `needs := #[widgetJsAll]` with
```lean
  needs := if (get_config? skipWidget).isSome then #[widgetJsVendored] else #[widgetJsAll]
```
(If `Job.async` does not typecheck under Lake 5.0, mirror the shape of the existing `widgetPackageLock` target in the same file.) Verify: `lake build -KskipWidget=1 widgetJsVendored && ls $FORK/.lake/build/js` lists the vendored files.
- [ ] **Step 3: Append the Panther targets to `lakefile.lean`**
```lean
lean_lib Panther where
  roots := #[`Panther]

lean_lib PantherTest where
  roots := #[`PantherTest]

lean_exe panther_veil_minip where
  root := `Panther.Protocols.Minip.Main
```
- [ ] **Step 4: Create the roots and `.dockerignore`**
`Panther.lean`: `import Veil` (imports of `Panther.*` modules are added by later tasks). `PantherTest.lean`: `import Panther`.
`.dockerignore`:
```
.lake/
widget/node_modules/
.git/
Benchmarks/
Examples/
docs/
```
- [ ] **Step 5: Build without npm**
```bash
cd $FORK && lake build -KskipWidget=1 Veil Panther PantherTest 2>&1 | tee /tmp/claude/build0.log | tail -5; grep -c npm /tmp/claude/build0.log
```
Expected: build succeeds; grep count `0`.
- [ ] **Step 5b: Index the project for the Lean MCP** — call `lean_build` (lean-lsp MCP) once with a file under `$FORK` (e.g. `$FORK/Panther.lean`); afterwards `lean_diagnostic_messages($FORK/Panther.lean)` must return no errors. This is the only per-milestone `lean_build`; per-edit checks use `lean_diagnostic_messages`.
- [ ] **Step 6: Commit**
```bash
cd $FORK && git add lakefile.lean Panther.lean PantherTest.lean .dockerignore vendor/widget && git commit -m "build: add Panther/PantherTest libs, panther_veil_minip exe, skipWidget config with vendored widget bundle"
```

### Task T0.3: Probe A — does `#gen_spec` accept a `Nat` action parameter?

**Files:** Create `$FORK/PantherTest/ProbeNatEnumeration.lean`, `$FORK/docs/panther/port-diary.md`; modify `$FORK/PantherTest.lean`.

- [ ] **Step 1: Write the probe**
```lean
import Veil

veil module ProbeNat
individual x : Bool
#gen_state
after_init { x := false }
action step (n : Nat) {
  require n < 3
  x := true
}
invariant [trivial] True
#gen_spec
end ProbeNat

veil module ProbeBv64
individual y : Bool
#gen_state
after_init { y := false }
action tick (t : BitVec 64) {
  require t > 0
  y := true
}
invariant [trivial] True
#gen_spec
end ProbeBv64
```
(`ProbeBv64` settles whether `Label`'s derived `Enumeration`/`FinEncodableInjOnly` instances tolerate the 2⁶⁴-valued `now_ms`/`time` parameters every Minip action carries. Expected failure mode: Veil provides `Enumeration (BitVec n)` (`Veil/Frontend/Std.lean:257-259`, an eager `List.finRange (2^n)`) but **no `FinEncodable (BitVec n)`**, so the label's `deriving FinEncodableInjOnly` cannot elaborate. Remedy, applied in this task if the error appears: create `$FORK/Panther/Nct/Instances.lean` with `instance : Veil.FinEncodable (BitVec n)` built from `card := 2^n` and the equivalence `BitVec.toFin`/`BitVec.ofFin` (check the class's exact fields with `lean_declaration_file Veil.FinEncodable` first), import it from `Panther.lean` and from every file that declares a `veil module`, re-run the probe. Only if elaboration still hangs does D17's `now_ms` width drop to `BitVec 32` (ms since start); either way the diary records the outcome.)
- [ ] **Step 2: Build and read the outcome**
```bash
cd $FORK && lake build -KskipWidget=1 PantherTest 2>&1 | tail -30
```
Expected: either an error mentioning `Enumeration`/`FinEncodableInjOnly` for `Label` (AR-8 confirmed) or success.
- [ ] **Step 3: Freeze the outcome as a test** — if it errored, wrap `#gen_spec` as `/-- error: <first line of the message> -/ #guard_msgs in #gen_spec`; if it succeeded, leave as is. Rebuild: expected success.
- [ ] **Step 4: Start the port diary** — `docs/panther/port-diary.md` with a table `| # | Ivy construct | Veil construct / gap | Evidence |` and entry `#0 Nat action parameter — <result of Probe A>; convention: BitVec/Bool/enum parameters only`.
- [ ] **Step 5: Commit**
```bash
cd $FORK && git add PantherTest/ProbeNatEnumeration.lean PantherTest.lean docs/panther/port-diary.md && git commit -m "test: probe #gen_spec with a Nat action parameter (AR-8); start port diary"
```

### Task T0.4: CI workflow

**Files:** Create `$FORK/.github/workflows/panther.yml`.

- [ ] **Step 1: Write the workflow**
```yaml
name: panther
on: [push, pull_request]
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - run: curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
      - run: echo "$HOME/.elan/bin" >> $GITHUB_PATH
      - run: lake exe cache get
      - run: lake build -KskipWidget=1 Panther PantherTest panther_veil_minip
```
- [ ] **Step 2: Validate YAML**
```bash
cd $FORK && python3 -c "import yaml; yaml.safe_load(open('.github/workflows/panther.yml')); print('ok')"
```
Expected: `ok`.
- [ ] **Step 3: Commit** — `git add .github/workflows/panther.yml && git commit -m "ci: build Panther targets on push"`.

### Task T0.5: Plugin stubs so PANTHER discovers `panther_veil`

**Files:** Create `$FORK/__init__.py`, `$FORK/config_schema.py`, `$FORK/panther_veil.py`, `$FORK/version_configs/minip/v0.yaml`, `$FORK/templates/minip/client_command_structured.jinja`, `$FORK/templates/minip/server_command_structured.jinja`; create `$PANTHER/tests/unit/test_plugins/test_services/test_panther_veil_config.py`.

**Interfaces:** Produces `PantherVeilConfig(ServiceConfig)` with fields `test: str`, `seed: int`, `iterations: int`, `timeout: int`; `PantherVeilServiceManager` registered as `panther_veil` (`PluginType.TESTER`).

- [ ] **Step 1: Write the failing test**
```python
"""Tests for PantherVeilConfig (mirrors test_panther_ivy_config.py)."""
import pytest

from panther.config.core.models.service import ImplementationType, ServiceConfig

pytestmark = pytest.mark.unit


def test_config_is_service_config():
    from panther.plugins.services.testers.panther_veil.config_schema import PantherVeilConfig

    c = PantherVeilConfig()
    assert isinstance(c, ServiceConfig)
    assert c.implementation.name == "panther_veil"
    assert c.implementation.type == ImplementationType.TESTERS
    assert c.protocol.name == "minip"
    assert c.test == "ping_server_test"
    assert c.iterations == 100
    assert c.seed == 0
    assert c.timeout == 120
    assert "plugin_config" not in PantherVeilConfig.model_fields
```
- [ ] **Step 2: Run it to see it fail**
```bash
cd $PANTHER && source .venv/bin/activate && pytest tests/unit/test_plugins/test_services/test_panther_veil_config.py -q
```
Expected: `ModuleNotFoundError` / import error.
- [ ] **Step 3: Write `config_schema.py`** — copy the `implementation`/`protocol` default-factory pattern from `$IVY/config_schema.py` (class `PantherIvyConfig`, lines ≈110–200) and adapt:
```python
"""Configuration schema for the panther_veil (Veil / Lean 4 NCT) tester plugin."""
from pydantic import Field

from panther.config.core.models.service import (
    ImplementationConfig,
    ImplementationType,
    ProtocolConfig,
    ServiceConfig,
    VersionBase,
)


class PantherVeilVersion(VersionBase):
    version: str = Field(default="v0", description="Tester build identifier")
    commit: str = Field(default="", description="Git commit of the fork")


class PantherVeilConfig(ServiceConfig):
    """Service configuration for panther_veil.

    Fields mirror the CLI of the `panther_veil_<protocol>` tester binary.
    """

    implementation: ImplementationConfig = Field(
        default_factory=lambda: ImplementationConfig(
            name="panther_veil", type=ImplementationType.TESTERS
        )
    )
    protocol: ProtocolConfig = Field(
        default_factory=lambda: ProtocolConfig(name="minip", version="v0", role="client")
    )
    test: str = Field(default="ping_server_test", description="Tester program")
    seed: int = Field(default=0, ge=0, description="PRNG + cvc5 seed")
    iterations: int = Field(default=100, ge=1, description="Counted events")
    timeout: int = Field(default=120, ge=1, description="Wall-clock seconds")
```
If `ImplementationConfig`/`ProtocolConfig` require other mandatory fields (check `panther/config/core/models/service.py`), add them exactly as `PantherIvyConfig` does.
- [ ] **Step 4: Write `panther_veil.py`** — copy the `__init__` signature and the `standard_tester_initialization(...)` call from `$IVY/panther_ivy.py:84-147`; class skeleton:
```python
"""panther_veil — Veil/Lean 4 Network-centric Compositional Testing tester plugin."""
from typing import Any, Dict, List, Union

from panther.core.command_processor.models.shell_command import ShellCommand
from panther.core.docker_builder.plugin_mixin.service_manager_docker_mixin import (
    ServiceManagerDockerMixin,
)
from panther.core.exceptions.error_handler_mixin import ErrorHandlerMixin
from panther.plugins.core.plugin_decorators import register_plugin
from panther.plugins.core.structures.plugin_type import PluginType
from panther.plugins.services.testers.tester_event_mixin import TesterManagerEventMixin
from panther.plugins.services.testers.tester_service_manager_mixin import (
    TesterServiceManagerMixin,
)


@register_plugin(
    plugin_type=PluginType.TESTER,
    name="panther_veil",
    version="0.1.0",
    description="Veil (Lean 4) NCT tester: SMT-sampled generation + executable-spec oracle",
    supported_protocols=["minip"],
    external_dependencies=["docker"],
)
class PantherVeilServiceManager(
    TesterServiceManagerMixin,
    ServiceManagerDockerMixin,
    TesterManagerEventMixin,
    ErrorHandlerMixin,
):
    OUTPUT_DIR = "panther_veil"

    def __init__(self, *args, **kwargs):  # replace with the exact PantherIvy signature
        super().__init__(*args, **kwargs)
        self.final_analysis_res: Dict[str, Any] = {}
        self._collected_outputs: Dict[str, Any] = {}

    def _do_prepare(self, plugin_manager=None):
        return None

    def generate_pre_compile_commands(self) -> List[Union[str, ShellCommand]]:
        return []

    def generate_compile_commands(self) -> List[Union[str, ShellCommand]]:
        return []

    def generate_post_compile_commands(self) -> List[Union[str, ShellCommand]]:
        return []

    def generate_pre_run_commands(self) -> List[Union[str, ShellCommand]]:
        return []

    def generate_post_run_commands(self) -> List[Union[str, ShellCommand]]:
        return []

    def get_output_patterns(self):
        return [
            ("trace_json", f"{self.OUTPUT_DIR}/trace.json"),
            ("metrics_json", f"{self.OUTPUT_DIR}/metrics.json"),
            ("tester_log", f"{self.OUTPUT_DIR}/tester.log"),
        ]

    def generate_run_command(self) -> Dict[str, Any]:
        return {"working_dir": "/opt/panther_veil", "command_binary": "", "command_args": [], "timeout": 120, "command_env": {}}

    def generate_deployment_commands(self) -> str:
        return ""

    def _do_run_tests(self) -> Dict[str, Any]:
        return self.get_test_results()

    def set_collected_outputs(self, outputs: Dict[str, Any]) -> None:
        self._collected_outputs = outputs

    def analyze_outputs(self) -> Dict[str, Any]:
        return {"passed": False, "success": False, "verdict": "not_run"}

    def get_test_results(self) -> Dict[str, Any]:
        return self.final_analysis_res or {"success": False, "errors": ["not run"]}
```
Every public method gets a Google-style docstring (Args/Returns) when it is fleshed out in T6.1 (CLAUDE.md code style; `black`/`isort`/`flake8` clean, line length 88). `__init__.py`: `"""panther_veil plugin package (part of the PANTHER framework)."""`. `version_configs/minip/v0.yaml`: copy `$PANTHER/panther/plugins/services/iut/minip/ping_pong/version_configs/functional.yaml` and set `version: "v0"`, `commit: "feat/spike"`. The two Jinja templates: copy `$IVY/templates/minip/client_command_structured.jinja` and `server_command_structured.jinja` verbatim.
- [ ] **Step 5: Run the test and discovery**
```bash
cd $PANTHER && pytest tests/unit/test_plugins/test_services/test_panther_veil_config.py -q && panther plugins list 2>/dev/null | grep -i panther_veil
```
Expected: `1 passed`; a line listing `panther_veil`.
- [ ] **Step 6: Commit (two repos)**
```bash
cd $FORK && git add __init__.py config_schema.py panther_veil.py version_configs/minip/v0.yaml templates/minip/client_command_structured.jinja templates/minip/server_command_structured.jinja && git commit -m "feat(plugin): panther_veil PANTHER plugin skeleton (config schema, manager stub, templates)"
cd $PANTHER && git add tests/unit/test_plugins/test_services/test_panther_veil_config.py panther/plugins/services/testers/panther_veil && git commit -m "test: panther_veil config schema; bump submodule"
```

### Task T0.6: Probe B — repair and validate the Ivy minip baseline

**Files:** In `$IVY` on branch `fix/minip-baseline`: modify `protocol-testing/minip/http_request_file.txt`, `_shared.py`, `version_configs/minip/*.yaml`, `templates/minip/*.jinja`; possibly create `protocol-testing/minip/minip_stack/minip_locale.ivy`. In `$PANTHER`: create `experiment-config/protocols/minip/experiment_config_panther_ivy_minip.yaml`.

- [ ] **Step 1: Typecheck the test locally** — follow `~/.claude/projects/-Users-elniak-Documents-Documents-Work-Project-Protocol-Testing-Security-PANTHER-master/memory/reference_local_ivy_typecheck_gate.md` on `protocol-testing/minip/minip_tests/server_tests/ping_server_test.ivy`. Expected: either clean, or errors naming `minip_net`/`pingd`/`net` (AR-1).
- [ ] **Step 2: If undefined, add `minip_locale.ivy`** modelled on `protocol-testing/apt/apt_stack/minip_locale.ivy` (`instance minip_net : …`, `alias net = minip_net`, `pingd` array type) and `include minip_locale` in `ping_shim.ivy`; re-run Step 1 until clean.
- [ ] **Step 3: Make generation satisfiable** — two defects: (a) `protocol-testing/minip/minip_stack/ping_file.ivy:50-55` opens the *literal* path `$PROOTPATH/PANTHER_IVY_BASE_DIR/protocol-testing/minip/http_request_file.txt` (no `getenv`), so the request is empty → `client_send_event` UNSAT → no ping; fix it the way `protocol-testing/quic/quic_utils/file.ivy:57` does (`getenv("PANTHER_IVY_BASE_DIR")`); (b) `printf 'ping' > protocol-testing/minip/http_request_file.txt` (4 bytes, no newline) so `ping_data = "ping"` satisfies `require f.data = ping_data ∧ f.data.end = 4`. Also note `config_schema.py:68` hard-codes `PYTHON_IVY_DIR` to a `linux-x86_64.egg` path: on an arm64 image the compile step fails — run the baseline with `docker.target_platform: linux/amd64` (emulation) or derive the path from `python3 -c "import panther_ms_ivy, os; print(os.path.dirname(panther_ms_ivy.__file__))"` in the template.
- [ ] **Step 4: Recognise receive-path violations** — `$IVY/_shared.py:17` is `ASSUMPTION_FAILED_PATTERN = re.compile(r"assumption_failed\(([^)]*)\)")`; change it to `re.compile(r"(?:assumption|assertion)_failed\(([^)]*)\)")` and rename the detail string at line ≈81 to "assumption/assertion failure(s)"; add a unit test in `$PANTHER/tests/unit/test_plugins/test_ivy_analysis_mixin.py` style asserting `assertion_failed(x)` yields `VERDICT_NON_COMPLIANT`.
- [ ] **Step 5: Addresses and stdout** — the three files `version_configs/minip/{functional,fail,flaky}.yaml` each hard-code `0x7F000001` six times (lines 23, 35, 40, 43, 63, 66); replace the `server_addr`/`client_addr` values by the placeholder syntax the Ivy resolver substitutes (find it with `grep -n "@{" $IVY/version_configs/quic/*.yaml $IVY/ivy_network_resolution_mixin.py | head`); remove the `> testers.log` redirect from `templates/minip/*.jinja` (or add `testers.log` to the Ivy output patterns).
- [ ] **Step 6: Experiment config** — `experiment_config_panther_ivy_minip.yaml`: copy the tester stanza shape from an existing Ivy experiment (`grep -rl panther_ivy $PANTHER/experiment-config | head -1`), set `implementation.name: panther_ivy`, `protocol: {name: minip, role: client, version: <the minip version yaml>, target: ping_pong_server}`, `test: ping_server_test`, `z3_source: pip`, `internal_iterations_per_test: 40`, `timeout: 180`; IUT `ping_pong` server `functional`, `docker.target_platform: linux/arm64` on this machine.
- [ ] **Step 7: Run (sandbox off; first build ≈30 min)**
```bash
cd $PANTHER && panther run --config experiment-config/protocols/minip/experiment_config_panther_ivy_minip.yaml
```
Expected in the tester stdout under `outputs/<date>/<id>/…`: ≥1 `> frame.ping.handle(` line, ≥1 `> ping_packet_event(` line, ≥1 `< recv_pong(` line, exit code 0. If not reached after two working sessions: record the defect list in the memo and switch gates 1–3 to absolute measurements (AR-1 fallback).
- [ ] **Step 8: Commit** — in `$IVY`: `git add <each touched path> && git commit -m "fix(minip): make the minip baseline runnable (locale, ping_data, assertion_failed, addresses, stdout)"`; in `$PANTHER`: `git add experiment-config/protocols/minip/experiment_config_panther_ivy_minip.yaml && git commit -m "config: Ivy minip baseline experiment"`. Do not bump the lean-tester submodule pointer until the branch is merged in PANTHER-Ivy.

### Task T1.1: Core types

**Files:** Create `$FORK/Panther/Nct/Types.lean`; modify `$FORK/Panther.lean`.

**Interfaces:** Produces `Panther.Nct.{ArgSort, Value, ArgSpec, ActionTemplate, NctModule}` used by every later task.

- [ ] **Step 1: Write the module**
```lean
import Lean.Data.Json
import Veil.Core.Tools.ModelChecker.ExecutionOutcome

namespace Panther.Nct

inductive ArgSort where
  | bv (width : Nat)
  | bool
  | enum (card : Nat)
deriving Repr, BEq, Inhabited

inductive Value where
  | bv (width : Nat) (val : Nat)
  | bool (b : Bool)
  | enum (idx : Nat)
deriving Repr, BEq, Inhabited

structure ArgSpec where
  name : String
  sort : ArgSort
deriving Repr, Inhabited

/-- One exported action's sampling template, emitted by `#gen_tester`. -/
structure ActionTemplate where
  action : String
  /-- SMT-LIB2 text: `set-logic`, declarations, assertions; no `check-sat`. -/
  smt : String
  /-- (SMT symbol, state field name, sort) for every pre-state field the template mentions. -/
  stateSyms : Array (String × String × ArgSort)
  /-- Free parameters in declaration order (after `generating`/`now_ms`). -/
  paramSyms : Array ArgSpec
  generatingSym : String
  nowSym : String
  weight : Float := 1.0
deriving Repr, Inhabited

/-- Everything the generic runtime needs from one Veil module. -/
structure NctModule (ρ σ κ : Type) where
  templates : Array ActionTemplate
  exec : κ → ρ → σ → List (Veil.ExecutionOutcome Int σ)
  mkLabel : String → Bool → BitVec 64 → Array Value → Option κ
  labelName : κ → String
  labelArgs : κ → String
  readField : σ → String → Option Value
  assertionInfo : Int → Option String
  stateJson : σ → Lean.Json

end Panther.Nct
```
- [ ] **Step 2: Import and build** — add `import Panther.Nct.Types` to `Panther.lean`; `cd $FORK && lake build -KskipWidget=1 Panther`. Expected: success.
- [ ] **Step 3: Commit** — `git add Panther/Nct/Types.lean Panther.lean && git commit -m "feat(nct): core types for templates and module contract"`.

### Task T1.2: cvc5 session over lean-cvc5

**Files:** Create `$FORK/Panther/Nct/Smt/Session.lean`, `$FORK/PantherTest/Session.lean`; modify `Panther.lean`, `PantherTest.lean`.

**Interfaces:** Produces `Panther.Nct.Smt.Session` with `create (tm : cvc5.TermManager) (template : String) (seed : Nat := 0) : IO Session`, `sym! : Session → String → IO cvc5.Term`, `push/pop : Session → IO Unit`, `assert : Session → cvc5.Term → IO Unit`, `checkSatAssuming : Session → Array cvc5.Term → IO cvc5.Result`, `unsatAssumptions : Session → IO (Array cvc5.Term)`, `value : Session → cvc5.Term → IO Value`, `mkValue : Session → Value → IO cvc5.Term`, `mkSelector : Session → String → IO cvc5.Term`, `mkEq/mkImp : Session → cvc5.Term → cvc5.Term → IO cvc5.Term`.

- [ ] **Step 1: Read the canonical parser loops** — `sed -n '55,175p' $FORK/.lake/packages/cvc5/cvc5Test/Unit/ApiInputParser.lean` (file verified to exist at the pin) and lean-smt's own in-process loop `sed -n '265,285p' $FORK/.lake/packages/smt/Smt/Reconstruct.lean` (`runQuery`: `InputParser.new solver`, `setStringInput query .SMT_LIB_2_6`, `cmd.invoke solver sm`); note the exact `setIncrementalStringInput`/`nextCommand`/termination idiom; `lean_hover_info` on `cvc5.InputParser.setIncrementalStringInput` and `cvc5.TermManager.mkBitVector` shows their defaulted trailing arguments.
- [ ] **Step 2: Write the failing test** (`PantherTest/Session.lean`)
```lean
import Panther.Nct.Smt.Session
open Panther.Nct Panther.Nct.Smt

/-- info: sat 5 -/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n(assert (bvugt x #x3))\n(assert (distinct x #x7))\n(assert (= x #x5))"
  let r ← s.checkSatAssuming #[]
  let v ← s.value (← s.sym! "x")
  match v with
  | .bv _ n => IO.println s!"{if r.isSat then "sat" else "unsat"} {n}"
  | _ => IO.println "bad value"
```
- [ ] **Step 3: Build to see it fail** — `lake build -KskipWidget=1 PantherTest`. Expected: unknown identifier `Panther.Nct.Smt.Session`.
- [ ] **Step 4: Write the session**
```lean
import cvc5
import Panther.Nct.Types

open cvc5

namespace Panther.Nct.Smt

structure Session where
  tm : TermManager
  solver : Solver
  sm : SymbolManager
  symbols : Std.HashMap String Term

def defaultOptions (seed : Nat) : List (String × String) :=
  [("incremental", "true"), ("produce-models", "true"),
   ("produce-unsat-assumptions", "true"),
   ("seed", toString seed), ("sat-random-seed", toString seed)]   -- cvc5 1.3.2: `seed` = global RNG, `sat-random-seed` = MiniSat (default SAT backend)

private def parseAll (parser : InputParser) (solver : Solver) (sm : SymbolManager) : Env Unit := do
  -- mirror cvc5Test/Unit/ApiInputParser.lean: iterate until the parser reports done
  while !(← parser.isDone) do
    let cmd ← parser.nextCommand
    let _ ← cmd.invoke solver sm

def Session.create (tm : TermManager) (template : String) (seed : Nat := 0) : IO Session := Env.runIO do
  let solver ← Solver.new tm
  for (k, v) in defaultOptions seed do
    solver.setOption k v
  let sm ← SymbolManager.new tm
  let parser ← InputParser.new solver sm
  parser.setIncrementalStringInput
  parser.appendIncrementalStringInput template
  parseAll parser solver sm
  let mut symbols : Std.HashMap String Term := {}
  for t in (← sm.getDeclaredTerms) do
    symbols := symbols.insert (toString t) t
  return { tm, solver, sm, symbols }

def Session.sym! (s : Session) (name : String) : IO Term :=
  match s.symbols[name]? with
  | some t => pure t
  | none => throw <| IO.userError s!"unknown SMT symbol `{name}`; known: {s.symbols.toList.map (·.1)}"

def Session.push (s : Session) : IO Unit := Env.runIO (s.solver.push 1)
def Session.pop (s : Session) : IO Unit := Env.runIO (s.solver.pop 1)
def Session.assert (s : Session) (t : Term) : IO Unit := Env.runIO (s.solver.assertFormula t)
def Session.checkSatAssuming (s : Session) (as : Array Term) : IO Result := Env.runIO (s.solver.checkSatAssuming as)
def Session.unsatAssumptions (s : Session) : IO (Array Term) := Env.runIO s.solver.getUnsatAssumptions
def Session.mkEq (s : Session) (a b : Term) : IO Term := Env.runIO (a.eqTerm b)
def Session.mkImp (s : Session) (a b : Term) : IO Term := Env.runIO (a.impTerm b)
def Session.mkSelector (s : Session) (name : String) : IO Term := Env.runIO do
  s.tm.mkConst (← s.tm.getBooleanSort) name

def Session.mkValue (s : Session) : Value → IO Term
  | .bv w n => Env.runIO (s.tm.mkBitVector w.toUInt32 n.toUInt64)
  | .bool b => Env.runIO (s.tm.mkBoolean b)
  | .enum i => Env.runIO (s.tm.mkIntegerOfString (toString i))

/-- Parse cvc5's printed value: `#b0101`, `#x1f`, `true`/`false`, `(_ bv5 4)`. -/
def decodePrinted (s : String) : Option Value :=
  if s == "true" then some (.bool true)
  else if s == "false" then some (.bool false)
  else if s.startsWith "#b" then
    let bits := s.drop 2
    some (.bv bits.length (bits.foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0))
  else if s.startsWith "#x" then
    let hex := s.drop 2
    some (.bv (hex.length * 4) (hex.foldl (fun acc c => acc * 16 + (c.toNat - (if c.isDigit then '0'.toNat else 'a'.toNat - 10))) 0))
  else if s.startsWith "(_ bv" then
    match (s.drop 5).splitOn " " with
    | [n, w] => (n.toNat?.bind fun n => (w.dropRight 1).toNat?.map fun w => .bv w n)
    | _ => none
  else none

def Session.value (s : Session) (t : Term) : IO Value := do
  let v ← Env.runIO (s.solver.getValue t)
  if v.isBitVectorValue then
    match v.getBitVectorValue 2 with
    | .ok bits => pure (.bv bits.length (bits.foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0))
    | .error e => throw <| IO.userError s!"getBitVectorValue: {e}"
  else if v.isBooleanValue then
    match v.getBooleanValue with
    | .ok b => pure (.bool b)
    | .error e => throw <| IO.userError s!"getBooleanValue: {e}"
  else
    match decodePrinted (toString v) with
    | some x => pure x
    | none => throw <| IO.userError s!"cannot decode solver value {toString v}"

end Panther.Nct.Smt
```
Adapt `mkBitVector`'s third argument and `setIncrementalStringInput`'s defaults to the signatures shown by `grep -n "extern_def mkBitVector\|extern_def setIncrementalStringInput" $FORK/.lake/packages/cvc5/cvc5.lean` (both take extra defaulted arguments).
- [ ] **Step 5: Build and run the test** — add imports to `Panther.lean`/`PantherTest.lean`; `lake build -KskipWidget=1 PantherTest`. Expected: success (the `#guard_msgs` passes: `sat 5`).
- [ ] **Step 6: Commit** — `git add Panther/Nct/Smt/Session.lean PantherTest/Session.lean Panther.lean PantherTest.lean && git commit -m "feat(nct): cvc5 session over lean-cvc5 (parse template, assumptions, values)"`.

### Task T1.3: Sampler — Ivy's `randomize`/`solve`

**Files:** Create `$FORK/Panther/Nct/Sampler.lean`; test in T1.4.

**Interfaces:** Produces `Panther.Nct.Sampler.sample (s : Session) (params : Array ArgSpec) (gen : StdGen) : IO (Option SampleResult × StdGen)` with `SampleResult := { values : Array Value, relaxations : Nat }`; `randomValue : ArgSort → StdGen → Value × StdGen`.

- [ ] **Step 1: Read the reference** — `sed -n '8355,8400p;8549,8600p' $IVY/ivy/ivy_to_cpp.py` (`add_alit`, `randomize`, `solve`, the `rand() % core.size()` relaxation).
- [ ] **Step 2: Write the sampler**
```lean
import Panther.Nct.Smt.Session

namespace Panther.Nct

structure SampleResult where
  values : Array Value
  relaxations : Nat
deriving Repr

def randomValue (sort : ArgSort) (gen : StdGen) : Value × StdGen :=
  match sort with
  | .bv w => let (n, g) := randNat gen 0 (2 ^ w - 1); (.bv w n, g)
  | .bool => let (n, g) := randNat gen 0 1; (.bool (n == 1), g)
  | .enum c => let (n, g) := randNat gen 0 (c - 1); (.enum n, g)

/-- Ivy `gen::solve`: propose random values as retractable assumptions; on unsat drop a
uniformly random member of the unsat core and retry; an empty core means "disabled". -/
partial def Sampler.sample (s : Smt.Session) (params : Array ArgSpec) (gen : StdGen)
    : IO (Option SampleResult × StdGen) := do
  s.push
  let mut gen := gen
  let mut assumptions : Array cvc5.Term := #[]
  for h : i in [0:params.size] do
    let p := params[i]
    let (v, g') := randomValue p.sort gen
    gen := g'
    let x ← s.sym! p.name
    let sel ← s.mkSelector s!"__sel_{i}"
    s.assert (← s.mkImp sel (← s.mkEq x (← s.mkValue v)))
    assumptions := assumptions.push sel
  let mut relax := 0
  let mut result : Option SampleResult := none
  repeat
    let r ← s.checkSatAssuming assumptions
    if r.isSat then
      let mut vals : Array Value := #[]
      for p in params do
        vals := vals.push (← s.value (← s.sym! p.name))
      result := some { values := vals, relaxations := relax }
      break
    else if r.isUnsat then
      let core ← s.unsatAssumptions
      if core.isEmpty then break
      let (k, g') := randNat gen 0 (core.size - 1)
      gen := g'
      let victim := toString core[k]!
      assumptions := assumptions.filter (fun t => toString t != victim)
      relax := relax + 1
    else
      break
  s.pop
  return (result, gen)

end Panther.Nct
```
- [ ] **Step 3: Build** — add `import Panther.Nct.Sampler` to `Panther.lean`; `lake build -KskipWidget=1 Panther`. Expected: success.
- [ ] **Step 4: Commit** — `git add Panther/Nct/Sampler.lean Panther.lean && git commit -m "feat(nct): randomized unsat-core-relaxation sampler (Ivy gen::solve port)"`.

### Task T1.4: Toy Veil module, hand-written template, sampler tests

**Files:** Create `$FORK/PantherTest/Toy.lean`, `$FORK/PantherTest/Sampler.lean`; modify `PantherTest.lean`.

**Interfaces:** Produces `Toy` (`veil module` with actions `step (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4)` requiring `v > 3 ∧ v ≠ 7`, and `noop`) and `PantherTest.Toy.stepTemplate : String`.

- [ ] **Step 1: Write the toy module**
```lean
import Veil

veil module Toy
individual x : Bool
#gen_state
after_init { x := false }

action step (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4) {
  require v > 3 ∧ v ≠ 7
  x := true
}

action noop (generating : Bool) (now_ms : BitVec 64) { }

invariant [trivial] True
#gen_spec
end Toy

namespace PantherTest.Toy
def stepTemplate : String :=
  "(set-logic ALL)\n(declare-const Toy_x Bool)\n(declare-const step_generating Bool)\n(declare-const step_now_ms (_ BitVec 64))\n(declare-const step_v (_ BitVec 4))\n(assert (and (bvugt step_v #x3) (distinct step_v #x7)))"
end PantherTest.Toy
```
- [ ] **Step 2: Write the sampler tests** (`PantherTest/Sampler.lean`)
```lean
import Panther.Nct.Sampler
import PantherTest.Toy
open Panther.Nct Panther.Nct.Smt

def allowed (n : Nat) : Bool := n > 3 && n != 7

def runSamples (seed : Nat) (count : Nat) : IO (List Nat) := do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm PantherTest.Toy.stepTemplate seed
  let mut gen := mkStdGen seed
  let mut out : List Nat := []
  for _ in [0:count] do
    let (r, g) ← Sampler.sample s #[{ name := "step_v", sort := .bv 4 }] gen
    gen := g
    match r with
    | some { values := #[.bv _ n], .. } => out := n :: out
    | _ => throw <| IO.userError "expected a sample"
  return out.reverse

/-- info: all-legal true; distinct 12; deterministic true -/
#guard_msgs in
#eval show IO Unit from do
  let a ← runSamples 42 200
  let b ← runSamples 42 200
  let distinct := (a.foldl (fun (acc : List Nat) n => if acc.contains n then acc else n :: acc) []).length
  IO.println s!"all-legal {a.all allowed}; distinct {distinct}; deterministic {a == b}"

/-- info: disabled true -/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm "(set-logic ALL)\n(declare-const y (_ BitVec 2))\n(assert (bvugt y #b11))"
  let (r, _) ← Sampler.sample s #[{ name := "y", sort := .bv 2 }] (mkStdGen 1)
  IO.println s!"disabled {r.isNone}"
```
- [ ] **Step 3: Build** — `lake build -KskipWidget=1 PantherTest`. Expected: success; both `#guard_msgs` hold (12 legal values: 4,5,6,8–15).
- [ ] **Step 4: Record first latency** — add to `PantherTest/Sampler.lean` a `#eval` timing 1000 samples with `IO.monoMsNow` and print `ms/sample`; note the number in the port diary (`#7 toy sampler latency`).
- [ ] **Step 5: Commit** — `git add PantherTest/Toy.lean PantherTest/Sampler.lean PantherTest.lean docs/panther/port-diary.md && git commit -m "test: toy Veil module + sampler properties (legality, coverage, determinism, disabled)"`.

### Task T2.1: `#gen_tester` — template emission through Veil's `veil_bmc` prefix and lean-smt

**Files:** Create `$FORK/Panther/Nct/Elab/GenTester.lean`; modify `Panther.lean`.

**Interfaces:** Produces the command `#gen_tester [act₁, act₂, …]` which, inside a finalized Veil module `M`, defines `M.<act>.template : Panther.Nct.ActionTemplate` per listed action and `M.nctModule : Panther.Nct.NctModule M.Theory (M.State M.FieldConcreteType) M.Label`.

- [ ] **Step 1: Read the two reference implementations** — `sed -n '165,276p' $FORK/.lake/packages/smt/Smt/Tactic/Smt.lean` (steps of the `smt` tactic: preprocessing, `genUniqueFVarNames`, `prepareSmtQuery`, `cmdsAsQuery`) and `sed -n '380,430p' $FORK/.lake/packages/../../Veil/Core/Tools/ModelChecker/Symbolic/TraceLang.lean` (how `sat trace` builds binders from `mod.actions`/`declarationAllParams`), plus `grep -n "def runGenExtractCommand\|def assembleEnumerableTransitionSystem" $FORK/Veil/Frontend/DSL/Action/Extract.lean`.
- [ ] **Step 2: Confirm the enabledness formula type** — `lean_run_code` with the snippet `import PantherTest.Toy\n#check @Toy.step.ext.wp\n#check @Toy.step.ext.tr\n#print Toy.State` (the MCP resolves the project from `$FORK`). Expected: a type of the form `(pre : SProp …) → (post : RProp …) → SProp …` (arguments order as in `Veil/Frontend/DSL/Action/Semantics/Definitions.lean:152-158`); adjust Step 3's syntax if the order differs.
- [ ] **Step 3: Write the elaborator skeleton**
```lean
import Lean
import Veil
import Smt
import Panther.Nct.Types

open Lean Elab Command Term Meta

namespace Panther.Nct.Elab

syntax (name := genTester) "#gen_tester" "[" ident,* "]" : command

/-- `∀ th st params, ¬ act.ext.wp (fun _ => True) (fun _ _ _ => False) th st`. -/
def mkEnablednessStx (mod : Veil.Module) (act : Veil.ProcedureSpecification) : TermElabM Term := do
  let extName := mkIdent (Veil.toExtName act.name)
  let params ← act.params.mapM fun p => `(bracketedBinder| ($(mkIdent p.name) : $(p.type)))
  let args := act.params.map (mkIdent ·.name)
  let th := mkIdent `th
  let st := mkIdent `st
  let theoryT ← mod.theoryStx
  -- SMT goals range over the ABSTRACT field representation, exactly as `sat trace` does
  -- (TraceLang.lean: `stateT ← `(term| $(mkIdent stateName) ($fieldAbstractDispatcher $sorts*))`);
  -- the executable `NextAct.extracted` uses `FieldConcreteType` instead (review R-1).
  let stateT ← `(term| $(mkIdent Veil.stateName) ($(Veil.fieldAbstractDispatcher) $(← mod.uninterpretedParamIdents)*))
  `(∀ ($th : $theoryT) ($st : $stateT) $params*,
      ¬ (($extName $args*).wp (fun _ => True) (fun _ _ _ => False) $th $st))

def sortOf? (ty : Expr) : MetaM (Option ArgSort) := do
  let ty ← whnfR ty
  match ty.getAppFnArgs with
  | (``Bool, #[]) => return some .bool
  | (``BitVec, #[w]) =>
    match (← whnf w).nat? with
    | some n => return some (.bv n)
    | none => return none
  | _ => return none

/-- Run the `veil_bmc` prefix, then lean-smt's preprocessing + query builder, on one action. -/
def templateFor (mod : Veil.Module) (act : Veil.ProcedureSpecification)
    : TermElabM (String × Array (String × ArgSort)) := do
  let goalStx ← mkEnablednessStx mod act
  let goalType ← elabTerm goalStx (some (mkSort levelZero))
  let mv ← mkFreshExprMVar goalType
  -- Exactly the `veil_bmc` sequence (Veil/Frontend/DSL/Tactic.lean:1328-1335) minus the final
  -- `veil_smt`, and minus `mkInferNonemptyIfUntrustedTactic` (private; only matters for
  -- uninterpreted sorts, which Toy/Minip do not have — set `veil.smt.trust true` while generating).
  let dsimpTac ← `(tactic| try dsimp [Inhabited.default, FieldAbstractType, State.Label.toDomain, State.Label.toCodomain])
  let prefixTac ← `(tactic| (veil_simp only [nextSimp]; veil_simp only [↓ existsQuantifierSimpGuarded];
                              veil_intros; veil_destruct; $dsimpTac:tactic; veil_simp only [smtSimp]; $dsimpTac:tactic))
  let goals ← Tactic.run mv.mvarId! (Tactic.evalTactic prefixTac)
  let [g] := goals | throwError "#gen_tester: expected one goal after simplification, got {goals.length}"
  -- lean-smt steps 1–4 of `Smt.smt` (Smt/Tactic/Smt.lean:165-200): preprocess, name fvars, build commands
  let (g, hs) ← smtPreprocess g          -- wraps Smt.Preprocess.applySteps exactly as `Smt.smt` does
  g.withContext do
    let (fvNames, _) ← Smt.genUniqueFVarNames
    let cmds ← Smt.prepareSmtQuery hs fvNames
    let query := Smt.Translate.Command.cmdsAsQuery (Smt.Translate.Command.setLogic "ALL" :: cmds)
    if query.any (fun c => c == '∀') || (query.splitOn "forall").length > 1 || (query.splitOn "exists").length > 1 then
      throwError "#gen_tester: template for {act.name} contains a quantifier (AR-7); flatten the spec"
    let mut syms : Array (String × ArgSort) := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if let some s ← sortOf? d.type then
        syms := syms.push (fvNames.getD d.fvarId d.userName.toString, s)
    return (query, syms)
where
  smtPreprocess (g : MVarId) : TermElabM (MVarId × List Expr) := do
    -- replicate `Smt.smt`'s call to `Smt.Preprocess.applySteps` with the default step list and
    -- return the new goal plus its hypotheses as `Expr`s (fvars) — see Step 1
    throwError "fill from Smt/Tactic/Smt.lean:165-200"

end Panther.Nct.Elab
```
Replace the `smtPreprocess` body with the exact calls from Step 1 (the function names are `Smt.Preprocess.applySteps` and the step list `[pushHintsToCtx, intros, negateGoal, normalize, embedding]`).
- [ ] **Step 4: Emit definitions** — in the command elaborator: `let mod ← Veil.getCurrentModule`; `mod.throwIfSpecNotFinalized`; if `(← getEnv).contains (mod.name ++ `NextAct ++ `extracted)` is false, run `Veil.Extract.runGenExtractCommand mod`; for each listed action: check D17 first — the first two parameters must be `generating : Bool` and `now_ms : BitVec 64`, else `throwError "#gen_tester: {act.name} must start with (generating : Bool) (now_ms : BitVec 64)"`; then `let (smt, syms) ← liftTermElabM (templateFor mod act)`; classify `syms` (lean-smt names the destructed state fields `st.<field>` and parameters by their binder names — the same `st{n}.field` / `_tr{n}_arg{m}_{param}` convention `buildTraceFromModel` in `Veil/Core/UI/Verifier/TraceCounterexample.lean` decodes) into `stateSyms` (names matching a field of `mod.signature`), `paramSyms` (names matching `act.params`, excluding `generating`/`now_ms`), `generatingSym`, `nowSym`; `elabCommand (← \`(def $(mkIdent (act.name ++ `template)) : Panther.Nct.ActionTemplate := { action := $(quote act.name.toString), smt := $(quote smt), stateSyms := …, paramSyms := …, generatingSym := …, nowSym := … }))`. Then emit `nctModule` with: `templates := #[$(listed).map (·.template)]`, `exec := fun l th st => Veil.Extract.extractAllOutcomes ($(mkIdent (mod.name ++ `NextAct ++ `extracted)) $theoryT $stateT l) th st`, `mkLabel` as a `match name, vals with` over the listed actions (decode `Value.bv w n` → `BitVec.ofNat w n`, `.bool b`), `labelName`/`labelArgs` via `match l with | .act … => …` over all `mod.actions`, `readField` as a `match f with` over `mod.signature` individuals (`st.<field>`), `assertionInfo := fun id => (Veil.extractAssertionSources (← Veil.globalEnv.get).assertions (← getFileMap))[id]?.map (fun i => s!"{i.procedureName}:{i.line}:{i.column}")` computed at elaboration into a literal array, `stateJson := toJson`. Where a field is accessed as `st.<field>`, confirm the projection syntax with `#check (default : Toy.State Toy.FieldConcreteType).x` first.
- [ ] **Step 5: Build** — `lake build -KskipWidget=1 Panther`. Expected: success. (If `Tactic.run` cannot see Veil's tactics, add `open Veil` / import `Veil.Frontend.DSL.Tactic`.)
- [ ] **Step 6: Commit** — `git add Panther/Nct/Elab/GenTester.lean Panther.lean && git commit -m "feat(nct): #gen_tester emits per-action SMT templates and the NctModule instance"`.

### Task T2.2: `#gen_tester` on the toy module — snapshot, equivalence, rejection

**Files:** Create `$FORK/PantherTest/GenTester.lean`; modify `PantherTest.lean`.

- [ ] **Step 1: Snapshot test**
```lean
import Panther.Nct.Elab.GenTester
import Panther.Nct.Sampler
import PantherTest.Toy
open Panther.Nct

namespace Toy
#gen_tester [step, noop]
end Toy

/-- info: <paste the printed template on first run> -/
#guard_msgs in
#eval IO.println Toy.step.template.smt

/-- info: #[{ name := "step_v", sort := Panther.Nct.ArgSort.bv 4 }] -/
#guard_msgs in
#eval IO.println (repr Toy.step.template.paramSyms)
```
Run once, paste the actual template text into the docstring (this is the snapshot; the symbol name for `v` must be reflected in `paramSyms`).
- [ ] **Step 2: Equivalence test** — sample 300 values through `Toy.step.template.smt` (using `paramSyms`) and through `PantherTest.Toy.stepTemplate`; assert both value sets equal `{4,5,6,8,…,15}` (`#guard_msgs` → `info: equal true`).
- [ ] **Step 3: Rejection test** — a module `Bad` with `action f (generating : Bool) (now_ms : BitVec 64) (o : Option Bool) { require o = some true }` and `/-- error: #gen_tester: … -/ #guard_msgs in #gen_tester [f]`. Expected: the build passes with the error captured.
- [ ] **Step 4: Build, then commit** — `lake build -KskipWidget=1 PantherTest`; `git add PantherTest/GenTester.lean PantherTest.lean && git commit -m "test: #gen_tester snapshot, sampler equivalence with hand template, rejection of Option"`.
- [ ] **Step 5 (M2 internal checkpoint):** if after two working sessions Step 1 still fails to produce a template, switch `templateFor` to channel capture: call the `veil_bmc`-equivalent with `Smt.initAsyncState name (some ch) (sendQuery := true)` and read the `.queryString` message from `ch` (Smt/Tactic/Smt.lean:203); if that also fails, fall back to approach B (reify `act.ext.wp`'s simplified `Expr` into `Smt.Term` by a local translator over `Eq`/`And`/`Not`/`BitVec` ops). Record the route taken in the port diary.

### Task T3.1: Oracle over the executable semantics

**Files:** Create `$FORK/Panther/Nct/Oracle.lean`, `$FORK/PantherTest/Oracle.lean`; modify roots.

**Interfaces:** Produces `Panther.Nct.Oracle.Outcome σ := ok (st : σ) | violation (exId : Int) (st : σ) | noSuccess` and `Oracle.runLabel (M : NctModule ρ σ κ) (l : κ) (th : ρ) (st : σ) : Outcome σ`.

- [ ] **Step 1: Failing test** (on Toy; learn the constructors first with `lean_run_code`: `import PantherTest.GenTester\n#check @Toy.Theory.mk\n#check @Toy.State.mk`)
```lean
import Panther.Nct.Oracle
import PantherTest.GenTester
open Panther.Nct

/-- info: ok true; violation true -/
#guard_msgs in
#eval show IO Unit from do
  let th : Toy.Theory := {}
  let st : Toy.State Toy.FieldConcreteType := default
  let good := Oracle.runLabel Toy.nctModule (.step true 0 5) th st
  let bad := Oracle.runLabel Toy.nctModule (.step true 0 2) th st
  IO.println s!"ok {good matches .ok _}; violation {bad matches .violation _ _}"
```
- [ ] **Step 2: Implementation**
```lean
import Panther.Nct.Types

namespace Panther.Nct.Oracle

inductive Outcome (σ : Type) where
  | ok (st : σ)
  | violation (exId : Int) (st : σ)
  | noSuccess

def runLabel (M : NctModule ρ σ κ) (l : κ) (th : ρ) (st : σ) : Outcome σ :=
  let outs := M.exec l th st
  match outs.find? (·.isSuccess) with
  | some (.success st') => .ok st'
  | _ =>
    match outs.find? (·.isAssertionFailure) with
    | some (.assertionFailure e s) => .violation e s
    | _ => .noSuccess

end Panther.Nct.Oracle
```
- [ ] **Step 3: Build, test, commit** — `lake build -KskipWidget=1 PantherTest`; `git add Panther/Nct/Oracle.lean PantherTest/Oracle.lean Panther.lean PantherTest.lean && git commit -m "feat(nct): oracle over Veil executable outcomes"`.

### Task T3.2: Trace, verdicts, artifacts

**Files:** Create `$FORK/Panther/Nct/Trace.lean`; modify `Panther.lean`.

**Interfaces:** Produces `Panther.Nct.Trace.Verdict := pass | specViolation (assertion : String) | malformedWire (hex : String) | timeout | testerBug (msg : String)`, `Verdict.exitCode : Verdict → UInt32` (0/1/1/3/2), `structure RunLog` with `logGen (name args : String) (stateJson : Json)`, `logRecv (name args : String) (stateJson : Json)`, `writeArtifacts (dir : System.FilePath) (seed iterationsDone : Nat) (v : Verdict) (metrics : Json) : IO Unit` writing `tester.log`, `trace.json`, `metrics.json`.

- [ ] **Step 1: Write it** — `trace.json` schema: `{"verdict": "pass|spec_violation|malformed_wire|timeout|tester_bug", "exit_code": n, "reason": str, "seed": n, "iterations_done": n, "events": [{"dir": "gen|recv", "name": str, "args": str, "state": {...}, "t_ms": n}], "final_state": {...}}`; `tester.log` lines follow Ivy's convention so one parser serves both testers: `> name(args)` for generated events and `< name(args)` for received/callback events (`$IVY/_shared.py:19`: `PROTOCOL_ACTIVITY_PATTERN = re.compile(r"^[<>]\s", re.MULTILINE)`).
- [ ] **Step 2: Unit test** — write then read back a two-event log; `#guard_msgs` on the parsed `verdict` and `exit_code`.
- [ ] **Step 3: Build, commit** — `git commit -m "feat(nct): trace log, verdicts, artifacts"`.

### Task T3.3: Enabled-set check on the toy module

**Files:** Create `$FORK/Panther/Nct/Enumerate.lean`, `$FORK/PantherTest/Enumerate.lean`.

- [ ] **Step 1: Implement** `Enumerate.enabled (M : NctModule ρ σ κ) (th : ρ) (st : σ) (candidates : List κ) : List κ := candidates.filter (fun l => Oracle.runLabel M l th st matches .ok _)`.
- [ ] **Step 2: Test** — candidates `(List.range 16).map (fun v => Toy.Label.step true 0 (BitVec.ofNat 4 v))`; sample 100 labels via the template; assert every sampled label ∈ enabled and `enabled.length = 12`.
- [ ] **Step 3: Commit** — `git commit -m "feat(nct): enabled-set cross-check (toy)"`.

### Task T4.1: Minip spec port (M4a)

**Files:** Create `$FORK/Panther/Protocols/Minip/Spec.lean`; modify `Panther.lean`, `docs/panther/port-diary.md`.

**Interfaces:** Produces `veil module Minip` with theory `client_ep server_ep : BitVec 48`, `ping_word : BitVec 32`, `request_len : BitVec 16`; state as listed; actions `frame_ping_handle`, `frame_pong_handle`, `frame_timestamp_handle`, `ping_packet_event`, `client_send_event`, `finalize` (all with leading `(generating : Bool) (now_ms : BitVec 64)`).

- [ ] **Step 1: Write the spec** (sources: `ping_frame.ivy:68-125`, `ping_packet.ivy:31-40`, `ivy_ping_client_behavior.ivy:51-73`, `ping_application.ivy:17-37`, `ping_endpoint.ivy:57-60`)
```lean
import Veil

veil module Minip

immutable individual client_ep : BitVec 48
immutable individual server_ep : BitVec 48
immutable individual ping_word : BitVec 32
immutable individual request_len : BitVec 16

individual ping_frame_pending : Bool
individual timestamp_frame_pending : Bool
individual queued_data_present : Bool
individual queued_tag : BitVec 8
individual queued_data : BitVec 32
individual queued_ts_present : Bool
individual queued_ts_time : BitVec 64
individual last_bp_ms : BitVec 64
individual current_time : BitVec 64
individual estimated_latency : BitVec 64
individual ping_length : BitVec 16
individual ping_packet_end : BitVec 16
individual ping_packet_finished : Bool
individual ping_data : BitVec 32

#gen_state

after_init {
  ping_frame_pending := false
  timestamp_frame_pending := false
  queued_data_present := false
  queued_tag := 0
  queued_data := 0
  queued_ts_present := false
  queued_ts_time := 0
  last_bp_ms := 0
  current_time := 0
  estimated_latency := 0
  ping_length := 0
  ping_packet_end := 0
  ping_packet_finished := false
  ping_data := ping_word
}

-- ping_frame.ivy:68-83 (around frame.ping.handle); f.data.end = 4 is structural for BitVec 32
action frame_ping_handle (generating : Bool) (now_ms : BitVec 64) (data : BitVec 32) {
  current_time := now_ms - last_bp_ms
  last_bp_ms := now_ms
  if generating then
    require data = ping_data
  require ¬ ping_frame_pending
  ping_frame_pending := true
  timestamp_frame_pending := true
  queued_data_present := true
  queued_tag := 0x01
  queued_data := data
}

-- ping_frame.ivy:90-108 (around frame.pong.handle)
action frame_pong_handle (generating : Bool) (now_ms : BitVec 64) (data : BitVec 32) {
  if generating then
    require data = ping_data
  else
    current_time := now_ms - last_bp_ms
    last_bp_ms := now_ms
    require current_time < 3000
  require ping_frame_pending
  ping_frame_pending := false
  timestamp_frame_pending := true
  queued_data_present := true
  queued_tag := 0x02
  queued_data := data
}

-- ping_frame.ivy:115-125 (around frame.timestamp.handle); `f.time := now` when generating ≡ require time = now
action frame_timestamp_handle (generating : Bool) (now_ms : BitVec 64) (time : BitVec 64) {
  if generating then
    require time = now_ms
  else
    estimated_latency := now_ms - time
  require timestamp_frame_pending
  timestamp_frame_pending := false
  queued_ts_present := true
  queued_ts_time := time
}

-- prefixes in Ivy order: around ping_packet_event (ping_packet.ivy:31-33), before (client_behavior.ivy:51-56); suffix clears the queue
action ping_packet_event (generating : Bool) (now_ms : BitVec 64) (src dst : BitVec 48)
    (tag : BitVec 8) (data : BitVec 32) (ts_time : BitVec 64) {
  require queued_data_present ∧ queued_ts_present
  require tag = queued_tag ∧ data = queued_data ∧ ts_time = queued_ts_time
  if generating then
    require src = client_ep
    require dst = server_ep
  queued_data_present := false
  queued_ts_present := false
}

-- client_behavior.ivy:61-73 + after app_send_event (ping_application.ivy:17-37) with ping_data constant
action client_send_event (generating : Bool) (now_ms : BitVec 64) (src dst : BitVec 48) (end_ : BitVec 16) {
  require src = client_ep
  require dst = server_ep
  require ping_length = ping_packet_end
  require ping_length < end_ ∧ end_ ≤ request_len
  require ¬ (end_ > ping_packet_end ∧ ping_packet_finished)
  ping_packet_end := end_
  ping_packet_finished := true
}

action finalize (generating : Bool) (now_ms : BitVec 64) { }

invariant [queue_tags] queued_data_present → (queued_tag = 0x01 ∨ queued_tag = 0x02)

#gen_spec

set_option veil.violationIsError true in
sat trace [ping_exchange] {
  frame_ping_handle
  frame_timestamp_handle
  ping_packet_event
  assert (¬ queued_data_present ∧ ping_frame_pending)
}

end Minip
```
- [ ] **Step 2: Build** — add `import Panther.Protocols.Minip.Spec` to `Panther.lean`; `lake build -KskipWidget=1 Panther`. Expected: success, including the `sat trace` (a 3-step exchange exists). Build-time SMT: in default mode `#gen_spec` may discharge `doesNotThrow` VCs through cvc5 during the build; bound it with `set_option veil.smt.timeout 20 in` before `#gen_spec` rather than enabling `veil.__modelCheckCompileMode` (that option skips `sat trace` and un-compiles `act.do`/`act.ext`). If `sat trace` reports "No satisfying trace exists", the port has a vacuity bug: check `require data = ping_data` vs `ping_data := ping_word` and the queue flags.
- [ ] **Step 3: Diary entries #1–#6** (queue scalars, BitVec widths, clock/`last_bp_ms`, loop removal, tls dropped, file dropped) with the Ivy line references above.
- [ ] **Step 4: Commit** — `git add Panther/Protocols/Minip/Spec.lean Panther.lean docs/panther/port-diary.md && git commit -m "feat(minip): Veil port of the minip client-tester spec (scalar state, generating/now_ms parameters)"`.

### Task T4.2: `#gen_tester` on Minip (M4b, part 1)

**Files:** Modify `$FORK/Panther/Protocols/Minip/Spec.lean` (append inside the module); create `$FORK/PantherTest/MinipTemplates.lean`.

- [ ] **Step 1: Emit** — before `end Minip`: `#gen_tester [frame_ping_handle, frame_timestamp_handle, ping_packet_event, client_send_event]`.
- [ ] **Step 2: Tests**
```lean
import Panther.Protocols.Minip.Spec
import Panther.Nct.Sampler
import Panther.Nct.Oracle
open Panther.Nct

/-- info: 4 templates; ping params #[{ name := "<v>", sort := Panther.Nct.ArgSort.bv 32 }] -/
#guard_msgs in
#eval IO.println s!"{Minip.nctModule.templates.size} templates; ping params {repr Minip.frame_ping_handle.template.paramSyms}"
```
(paste the real symbol name). Then a semantic test: from the initial state with `ping_word = 0x70696e67`, sampling `frame_ping_handle` (after binding `generating = true` and the state symbols — use the runtime helper `bindState` from T5.2 or bind by hand in the test) returns `data = 0x70696e67` on 50/50 draws; sampling `ping_packet_event` from the initial state is disabled (`none`); after executing `frame_ping_handle` and `frame_timestamp_handle` via `Oracle.runLabel`, `ping_packet_event` is enabled and yields `tag = 1`, `data = 0x70696e67`.
- [ ] **Step 3: Build, commit** — `git commit -m "feat(minip): templates for the four exported actions + sampling semantics tests"`.

### Task T4.3: Minip wire codec (M4b, part 2)

**Files:** Create `$FORK/Panther/Nct/Serdes.lean`, `$FORK/Panther/Protocols/Minip/Serdes.lean`, `$FORK/PantherTest/Serdes.lean`.

**Interfaces:** `Panther.Nct.Serdes.{putU8, putBE32, putBE64 : ByteArray → … → ByteArray; getU8, getBE32, getBE64 : ByteArray → Nat → Option …}`; `Minip.Wire := { tag : UInt8, data : BitVec 32, ts : BitVec 64 }`, `Minip.Wire.encode : Wire → ByteArray` (14 bytes: tag, data BE, `0x03`, ts BE), `Minip.Wire.decode : ByteArray → Except String Wire`.

- [ ] **Step 1: Golden-vector tests first**
```lean
/-- info: 01 70 69 6e 67 03 00 00 00 00 00 00 00 00 -/
#guard_msgs in
#eval IO.println (hex (Minip.Wire.encode { tag := 1, data := 0x70696e67, ts := 0 }))
/-- info: error expected 14 bytes, got 5 -/
#guard_msgs in
#eval IO.println (match Minip.Wire.decode (ByteArray.mk #[1,0x70,0x69,0x6e,0x67]) with | .ok _ => "ok" | .error e => s!"error {e}")
```
plus a Plausible property: `#test ∀ (d t : Nat) (b : Bool), let w : Minip.Wire := { tag := if b then 1 else 2, data := BitVec.ofNat 32 d, ts := BitVec.ofNat 64 t }; Minip.Wire.decode w.encode = .ok w` (derive `BEq`/`Repr` for `Wire`).
- [ ] **Step 2: Implement** (decode is total: size check, tag ∈ {1,2}, second tag = 3; everything else `.error`).
- [ ] **Step 3: Build, commit** — `git commit -m "feat(minip): 14-byte wire codec with golden vectors and round-trip property"`.

### Task T4.4: Shim — labels ↔ wire, addresses (M4b, part 3)

**Files:** Create `$FORK/Panther/Protocols/Minip/Shim.lean`.

**Interfaces:** `Minip.Shim.epOfSocket : Std.Net.SocketAddressV4 → BitVec 48` (`addr ++ port`), `socketOfEp : BitVec 48 → Std.Net.SocketAddressV4`; `Shim.outgoing : Minip.Label → Option Minip.Wire` (`ping_packet_event g now src dst tag data ts ↦ some {tag, data, ts}`, else `none`); `Shim.replayLabels (now : BitVec 64) (src dst : BitVec 48) (w : Minip.Wire) : List Minip.Label` = `[ <tag-dispatched handler> false now w.data, frame_timestamp_handle false now w.ts, ping_packet_event false now src dst w.tag w.data w.ts ]` where tag `1 → frame_ping_handle`, `2 → frame_pong_handle`.

- [ ] **Step 1: Tests** — `replayLabels` on a 0x01-tagged wire yields `frame_ping_handle` first (AR-4); `epOfSocket ∘ socketOfEp = id` on `10.0.0.1:4443`.
- [ ] **Step 2: Implement; build; commit** — `git commit -m "feat(minip): shim (address encoding, tag-dispatched replay, outgoing wire)"`.

### Task T5.1: UDP runtime wrapper

**Files:** Create `$FORK/Panther/Nct/Runtime/Udp.lean`.

**Interfaces:** `Panther.Nct.Runtime.Conn := { sock : Std.Internal.IO.Async.UDP.Socket, peer : Std.Net.SocketAddress }`; `Conn.open (bind : Std.Net.SocketAddressV4) (peer : Std.Net.SocketAddressV4) : IO Conn`; `Conn.send : Conn → ByteArray → IO Unit` (`(sock.send b (some peer)).block`); `Conn.startReceiver : Conn → Std.CloseableChannel (ByteArray × Std.Net.SocketAddress × Nat) → IO Unit` (spawns an `Async.async` loop: `recv 2048` → `IO.monoMsNow` → `ch.send`; on error closes the channel); `monoMs : IO Nat := IO.monoMsNow`.

- [ ] **Step 1: Channel API (verified at v4.28.0, `src/Std/Sync/Channel.lean:634-778`)** — use `Std.CloseableChannel α`: `CloseableChannel.new (capacity : Option Nat := none) : BaseIO (CloseableChannel α)`, `send : CloseableChannel α → α → BaseIO (Task (Except Error Unit))`, `tryRecv : … → BaseIO (Option α)`, `recv : … → BaseIO (Task (Option α))`, `close : … → EIO Error Unit`, and **`recvSelector : CloseableChannel α → Selector (Option α)`** (`none` = channel closed). There is no plain `Std.Channel.recvSelector`; do not look for one.
- [ ] **Step 2: Loopback test** — two `Conn`s on `127.0.0.1` ephemeral ports (`bind` port 0 then `getSockName`), send 14 bytes one way, receiver channel yields them within 200 ms (`#guard_msgs` → `info: received 14`).
- [ ] **Step 3: Implement; build; commit** — `git commit -m "feat(runtime): UDP connection wrapper with receive task and channel"`.

### Task T5.2: Main loop (Ivy scheduler parity)

**Files:** Create `$FORK/Panther/Nct/Scheduler.lean`, `$FORK/Panther/Nct/Runtime/Loop.lean`.

**Interfaces:** `Scheduler.draw (weights : Array Float) (gen : StdGen) : Option Nat × StdGen` (index of the action, or `none` for the idle branch; total = Σw + 5.0); `Loop.Config := { seed iterations : Nat, timeoutMs : Nat, logDir : System.FilePath }`; `Loop.run (M : NctModule ρ σ κ) (th : ρ) (st₀ : σ) (conn : Conn) (outgoing : κ → Option ByteArray) (replay : BitVec 64 → Std.Net.SocketAddress → ByteArray → Except String (List κ)) (cfg : Config) : IO Trace.Verdict`; `bindState (s : Session) (t : ActionTemplate) (M) (st) (now : BitVec 64) : IO Unit` asserts `generatingSym = true`, `nowSym = now`, and each `stateSyms` equality from `M.readField`.

- [ ] **Step 1: Scheduler unit test** — with weights `#[1,1,1,1]` over 10 000 draws, the idle branch frequency is within ±2% of 5/9 and each action within ±2% of 1/9.
- [ ] **Step 2: Loop** — per §4.2: sessions created per template at start; loop while `done < iterations` and `monoMs - t0 < timeoutMs`: draw; action ⇒ `s.push`; `bindState`; `Sampler.sample` (which nests its own push/pop); `s.pop`; `none` ⇒ continue (redraw, not counted); `some vals` ⇒ `M.mkLabel name true now vals` ⇒ `Oracle.runLabel`: `.ok st'` ⇒ commit, `outgoing l` ⇒ round-trip check (`replay` of the bytes must parse) ⇒ `conn.send`, `logGen`, `done += 1`; `.violation/.noSuccess` ⇒ `testerBug`; idle branch ⇒ `Selectable.one #[Selectable.case ch.recvSelector (fun | some msg => handleDatagram msg | none => pure ()), Selectable.case (← Selector.sleep 5) (fun _ => pure ())]`; `handleDatagram (bytes, from, tMs)` ⇒ `replay now from bytes`: `.error e` ⇒ verdict `malformedWire (hex bytes)`; `.ok labels` ⇒ fold `Oracle.runLabel`: `.violation e s` ⇒ `specViolation (M.assertionInfo e |>.getD (toString e))`; else commit, `logRecv`, `done += 1`. On exit: `finalize` label executed; `writeArtifacts`.
- [ ] **Step 3: Build; commit** — `git commit -m "feat(runtime): Ivy-parity weighted scheduler and main loop"`.

### Task T5.3: CLI entry point

**Files:** Create `$FORK/Panther/Protocols/Minip/Main.lean`.

- [ ] **Step 1: Args** — `--seed N --iterations N --server A.B.C.D:PORT --client A.B.C.D:PORT --timeout-ms N --log-dir PATH` (hand-parsed; `--help` prints usage; bad args exit 2). Theory: `{ client_ep := Shim.epOfSocket client, server_ep := Shim.epOfSocket server, ping_word := 0x70696e67, request_len := 4 }` (confirm field order with `lean_run_code`: `import Panther.Protocols.Minip.Spec\n#check @Minip.Theory.mk`); initial state via the module's executable initializer (`Veil.Extract.extractValidStates (Minip.<initializer>.extracted …) th default |>.head!` — name from `Veil.toExtractedName (Veil.toExtName Veil.initializerName)`). Adapters for `Loop.run`: `replay := fun now from bytes => (Minip.Wire.decode bytes).map (Minip.Shim.replayLabels now (Minip.Shim.epOfSocket from) clientEp)` (src = the IUT's address, dst = our client endpoint) and `outgoing := fun l => (Minip.Shim.outgoing l).map (·.encode)`.
- [ ] **Step 2: Exit codes** — `main` returns `Verdict.exitCode`.
- [ ] **Step 3: Build the exe** — `lake build -KskipWidget=1 panther_veil_minip && .lake/build/bin/panther_veil_minip --help`. Expected: usage text, exit 0.
- [ ] **Step 4: Commit** — `git commit -m "feat(minip): panther_veil_minip CLI"`.

### Task T5.4: Fake minip server and loopback verdict tests

**Files:** Create `$FORK/PantherTest/FakeServer.lean`, `$FORK/PantherTest/Loopback.lean`.

**Interfaces:** `FakeServer.Behaviour := functional (delayMs : Nat) | pongAsPing | truncated13 | noTimestamp5 | doublePong | unsolicitedAfterFirst | garbageByte`; `FakeServer.start (b : Behaviour) : IO (Std.Net.SocketAddressV4 × IO Unit)` (returns bound address + stop).

- [ ] **Step 1: Server** — on ping `{1,d,ts}` reply per behaviour: functional → `{2,d,ts'}` after `delayMs`; `pongAsPing` → `{1,d,ts'}`; `truncated13` → first 13 bytes; `noTimestamp5` → `[2]++d`; `doublePong` → two replies; `unsolicitedAfterFirst` → normal reply then an extra pong 300 ms later; `garbageByte` → `{2, d xor 0xFF, ts'}`.
- [ ] **Step 2: Verdict table test** (expected classes per §4.4): functional(50) → `pass`; pongAsPing → `spec_violation` naming `frame_ping_handle`; truncated13 → `malformed_wire`; noTimestamp5 → `malformed_wire`; doublePong → `spec_violation` (`ping_frame_pending`); unsolicitedAfterFirst → `spec_violation`; garbageByte → `pass` (control); functional(3500) → `spec_violation` (`current_time < 3000`). Each run: `iterations := 6`, `timeoutMs := 8000`, `#guard_msgs` on `verdict` strings.
- [ ] **Step 3: Build; commit** — `git commit -m "test: fake minip server behaviours and loopback verdict table"`.

### Task T6.1: Plugin glue — run command, output analysis, tests

**Files:** Modify `$FORK/panther_veil.py`; create `$PANTHER/tests/unit/test_plugins/test_services/test_panther_veil_manager.py`.

- [ ] **Step 1: Tests first** — (a) `generate_run_command()` returns `working_dir == "/opt/panther_veil"`, `command_binary == "./.lake/build/bin/panther_veil_minip"`, args containing `--seed=7`, `--iterations=50`, `--log-dir=/app/logs/panther_veil`, `--server=<ip>:4443`; (b) `analyze_outputs()` on `_collected_outputs = {"trace_json_tester": json.dumps({"verdict": "pass", "exit_code": 0})}` returns `passed True`; on `{"verdict": "spec_violation", ...}` returns `passed False`, `verdict == "spec_violation"`; on missing key returns `passed False`, `verdict == "missing_trace"`. Construct the manager the way `test_panther_ivy_*` tests do (look at `tests/unit/test_plugins/test_ivy_analysis_mixin.py` for the fixture pattern).
- [ ] **Step 2: Implement** — first confirm the output-pattern hook PANTHER core actually calls (`grep -rn "get_output_patterns" $PANTHER/panther/core | head`; `IvyOutputPatternMixin` defines it on the Ivy side — if core expects another name, implement that one and keep `get_output_patterns` as the single source of truth); then `generate_run_command`: read `seed`, `iterations`, `timeout` from `self.service_config_to_test`; server IP: reuse the resolver PANTHER already gives testers (`grep -rn "def resolve_service_ip\|ip_of_service\|get_service_ip" $PANTHER/panther/core $PANTHER/panther/plugins/services | head`); if none exists in core, port the minimal function from `$IVY/ivy_network_resolution_mixin.py` (the `protocol.target` → service IP lookup) into `panther_veil.py`; `generate_deployment_commands` returns the rendered structured template (same renderer call as `panther_ivy.py:579-603`); `load_version` on the config class resolves `version_configs/<protocol.name>/<protocol.version>.yaml` relative to the plugin directory — do not copy `PantherIvyConfig.load_version`, which hard-codes the `quic/` subdirectory (`$IVY/config_schema.py:247-252`); the tester stanza's `protocol.version` is `v0` regardless of the IUT variant; `analyze_outputs`: find the first key starting with `trace_json`, `json.loads`, `passed = verdict == "pass"`, return `{"passed", "success": passed, "verdict", "exit_code", "reason", "errors": []}`; `_do_run_tests`/`get_test_results`/`set_collected_outputs` as in `panther_ivy.py:814-960` but reading `analysis["passed"]`.
- [ ] **Step 3: Run** — `pytest tests/unit/test_plugins/test_services/ -q -k panther_veil`. Expected: all pass.
- [ ] **Step 4: Commit (both repos)** — fork: `git add panther_veil.py && git commit -m "feat(plugin): run command, output analysis from trace.json"`; PANTHER: `git add tests/unit/test_plugins/test_services/test_panther_veil_manager.py panther/plugins/services/testers/panther_veil && git commit -m "test: panther_veil manager; bump submodule"`.

### Task T6.2: Tester image

**Files:** Replace `$FORK/Dockerfile`.

- [ ] **Step 1: Check the build args PANTHER passes** — `grep -n "BASE_IMAGE\|build_args\|buildargs" $PANTHER/panther/core/docker_builder/docker_builder.py | head -20`.
- [ ] **Step 2: Write the Dockerfile**
```dockerfile
ARG BASE_IMAGE=ubuntu:24.04
FROM ${BASE_IMAGE}
ARG DEBIAN_FRONTEND=noninteractive
ARG VERSION=feat/spike
ARG Z3_SOURCE=""
ARG TARGETPLATFORM=""
# clang + libc++ are what lean-cvc5 compiles ffi.cpp with when no prebuilt Lake artifact matches (Veil's CI installs the same)
RUN apt-get update && apt-get install -y --no-install-recommends curl git build-essential unzip ca-certificates clang lld libc++-dev libc++abi-dev \
    && update-alternatives --install /usr/bin/cc cc /usr/bin/clang 100 && apt-get clean
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /opt/panther_veil
COPY lean-toolchain lakefile.lean lake-manifest.json ./
RUN elan toolchain install "$(cat lean-toolchain)"
COPY . .
RUN lake exe cache get && \
    (lake build -KskipWidget=1 panther_veil_minip || (rm -rf .lake/packages/cvc5 && lake build -KskipWidget=1 panther_veil_minip))
RUN mkdir -p /app/logs/panther_veil
CMD ["/bin/bash"]
```
- [ ] **Step 3: Build locally (sandbox off)** — `cd $FORK && docker build -t panther_veil:dev .` Expected: image builds; `docker run --rm panther_veil:dev ./.lake/build/bin/panther_veil_minip --help` prints usage.
- [ ] **Step 4: Commit** — `git add Dockerfile && git commit -m "build: tester image (elan v4.28.0, mathlib cache, lean-cvc5 retry)"`.
- [ ] **Step 5 (optional, after M7 if image size matters):** add a second stage `FROM ubuntu:24.04` that copies only `.lake/build/bin/panther_veil_minip` (statically linked against cvc5 and the Lean runtime; needs `libstdc++6`, `libgmp10`) to cut the multi-GB Mathlib layer from the runtime image.

### Task T6.3: IUT variants for the mutant table

**Files:** In `$PANTHER/panther/plugins/services/iut/minip/ping_pong/`: modify `src/fail/miniP_server.c`, `src/flaky/miniP_server.c` (include fix); create `src/{fast,slow,m1_pong_as_ping,m2b_truncated,m3_no_timestamp,m4_double_pong,m5_unsolicited}/` (copies of `src/functional/` with one edit each), `version_configs/{fast,slow,m1_pong_as_ping,m2b_truncated,m3_no_timestamp,m4_double_pong,m5_unsolicited}.yaml`; modify `$PANTHER/panther/plugins/protocols/client_server/minip/minip.py` (`register_protocol(versions=[...])`).

- [ ] **Step 1: Include fix** — `sed -i '' 's/#include "delay_fail.h"/#include "delay.h"/' src/fail/miniP_server.c; sed -i '' 's/#include "delay_flaky.h"/#include "delay.h"/' src/flaky/miniP_server.c`; compile check: `gcc -fsyntax-only src/fail/miniP_server.c` (expected: no errors about missing headers).
- [ ] **Step 2: Variants** — for each: `cp -r src/functional src/<name>`; edits anchored on `grep -n "sendto\|MIN_DELAY\|encode_msg\|type1" src/<name>/miniP_server.c src/<name>/delay.h`: `fast`: `MIN_DELAY 0`, guard the `(TIMEOUT-MIN_DELAY-SAFETY)*1001` expression against 0, and raise the server's idle `poll` timeout (`miniP_server.c:47-51`, 3 s → 30 s) so tester start-up can never kill the IUT during measurement runs; `slow`: `MIN_DELAY 3`, max 4 s; `m1_pong_as_ping`: reply `type1 = 0x01`; `m2b_truncated`: `sendto(..., 13, ...)`; `m3_no_timestamp`: send 5 bytes (`type1` + 4 data); `m4_double_pong`: call the reply `sendto` twice; `m5_unsolicited`: after the first reply, `usleep(300000)` and send one extra pong. Each yaml: copy `functional.yaml`, set `version`/`commit` to the variant name.
- [ ] **Step 3: Registry + build path** — add the names to `register_protocol(versions=[...])` in `minip.py`; confirm which Dockerfile the builder uses for this plugin (`grep -n "buildkit\|Dockerfile" $PANTHER/panther/core/docker_builder/docker_builder.py | head`) and make the chosen one copy/compile `src/${VERSION}/`; bind address: ensure the server command template uses the service IP or `0.0.0.0` (check `templates/server_command_structured.jinja` + `version_configs` `network.source`).
- [ ] **Step 4: Unit test** — extend an existing minip IUT test (`grep -rl ping_pong $PANTHER/tests/unit | head -1`) with a parametrised test asserting each new version loads via the plugin's `load_version`.
- [ ] **Step 5: Commit** — `git add panther/plugins/services/iut/minip/ping_pong/src panther/plugins/services/iut/minip/ping_pong/version_configs panther/plugins/protocols/client_server/minip/minip.py tests/... && git commit -m "feat(minip-iut): mutant variants for gate 3 + fail/flaky include fix"`.

### Task T6.4: PANTHER experiment for `panther_veil` and the end-to-end run

**Files:** Create `$PANTHER/experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`.

- [ ] **Step 1: Config** — tester service `panther_veil_client` (`implementation: {name: panther_veil, type: <tester type string used by the Ivy experiment found in T0.6 Step 6>}`, `protocol: {name: minip, version: v0, role: client, target: ping_pong_server}`, `test: ping_server_test`, `seed: 1`, `iterations: 50`, `timeout: 120`) and IUT `ping_pong_server` `functional` (copy from `experiment_config_minip.yaml`).
- [ ] **Step 2: Validate** — `panther config validate --config experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml`. Expected: valid.
- [ ] **Step 3: Run (sandbox off)** — PANTHER starts the IUT before the tester, and the `functional` server exits after 3 s without a ping (`miniP_server.c:47-51`), so the tester's start-up (template parsing is milliseconds) must not be delayed by the container entrypoint; if the first run shows the IUT exiting early, switch the experiment to the `fast` variant (30 s idle timeout, T6.3). `panther run --config …`. Expected: experiment PASS; `outputs/<date>/<id>/…/panther_veil/trace.json` with `"verdict": "pass"`; `analyze_outputs` reported `passed: true`.
- [ ] **Step 4: Commit** — `git add experiment-config/protocols/minip/experiment_config_panther_veil_minip.yaml && git commit -m "config: panther_veil vs ping_pong minip experiment"`.

### Task T7.1: Measurement harness

**Files:** Create `$FORK/scripts/measure/run_matrix.py`, `parse_outputs.py`, `report.py`.

- [ ] **Step 1: `run_matrix.py`** — inputs: list of (tester ∈ {panther_veil, panther_ivy}, variant, seed); for each, write a temporary experiment YAML from the two templates above with `iterations=200` (`internal_iterations_per_test=200` for Ivy), run `panther run`, timestamp the tester stdout lines as they arrive (`stdbuf -oL`, `time.monotonic()` per line), and store `{tester, variant, seed, exit_code, stdout_lines_ts, outputs_dir}` as JSON lines.
- [ ] **Step 2: `parse_outputs.py`** — Ivy: count `> `/`< ` lines, find `assumption_failed`/`assertion_failed`/abort (exit 134), rate = counted events / (last−first timestamp); Veil: read `metrics.json`/`trace.json`. Emit per-run records `{solver_calls, per_query_ms_p50_p95, relaxations, events_per_s, verdict_class, first_detection_iteration}`.
- [ ] **Step 3: `report.py`** — gate tables: Gate 1 (fast variant, both testers, 5 seeds), state-scaling probe (runs the toy-derived synthetic module `PantherTest/Scaling.lean` with N ∈ {0,10,100,1000} extra bound fields — add that module: N extra `individual`s referenced by one `require`), Gate 2 histograms/entropy (toy + action-choice sequence), Gate 3 matrix vs the pre-registered expected classes, Gate 4 `cloc Panther/ PantherTest/ *.py`.
- [ ] **Step 4: Dry run** — `python3 scripts/measure/run_matrix.py --dry-run` prints the planned matrix. Commit: `git commit -m "feat(measure): matrix runner, parsers, gate report"`.

### Task T7.2: Run the gates

- [ ] **Step 1 (sandbox off):** Ivy baseline (repaired, T0.6) and `panther_veil` on `fast` × 5 seeds; `functional` × 2 seeds; mutants m1–m8 × (1 seed; m5 × 5).
- [ ] **Step 2:** `python3 scripts/measure/report.py --out $PANTHER/docs/superpowers/specs/2026-XX-XX-nct-lean4-spike-memo.md`.
- [ ] **Step 3:** Commit the raw JSON lines under `$FORK/scripts/measure/results/` (`git add -f` if ignored) — `git commit -m "data: spike gate runs"`.

### Task T7.3: Memo and go/no-go

**Files:** Create `$PANTHER/docs/superpowers/specs/<date>-nct-lean4-spike-memo.md`.

- [ ] **Step 1: Sections** — Gate tables; port diary (copied); `#gen_tester` translation coverage (actions attempted/succeeded, constructs rejected); Veil internals touched (list with upstream SHA); Ivy baseline defects found and fixed (AR-1); threats to validity (I7); go/no-go recommendation against §9 and the Checkpoint-2 (QUIC Initial-flight) risk (AR-18).
- [ ] **Step 2: Commit** — `git add -f docs/superpowers/specs/<date>-nct-lean4-spike-memo.md && git commit -m "docs: NCT-in-Lean4 spike measurements memo and go/no-go"`.
- [ ] **Step 3: Memory** — update `~/.claude/projects/…/memory/nct-lean4-feasibility.md` (decisions D1–D17, outcome) and add a handoff memo per the project's memory conventions.

## C. Self-review (run after writing; fixes applied inline)

1. **Spec coverage:** D1–D17 → T0.1/T0.5 (seed plugin, layout, name), T2.1 (bridge A), T1.3 (sampler), T4.1 (D17, monitors, scalars), T6.x (glue), T7.x (gates, memo); AR-1 → T0.6; AR-2/3/4/5 → T5.2/T4.1/T4.4; AR-6 → T4.1; AR-7/8 → T0.3/T4.1/T2.2; AR-9/10 → T2.1; AR-11 → T1.2; AR-12 → T5.1/T5.2; AR-13 → T0.2; AR-14/15 → T5.4/T6.3/T7.1; AR-16 → T0.2/T0.5; AR-17 → T5.2; AR-19 → T2.2 Step 5, M4 split. Checkpoint-2 evidence (diary, coverage, internals) → T7.3.
2. **Placeholder scan:** the only intentionally deferred bodies are `smtPreprocess` (T2.1, to be filled from the named reference lines) and snapshot docstrings pasted on first run (T2.2, T4.2) — both carry the exact command that produces the content.
3. **Type consistency:** `Value.bv width val`, `ArgSort.bv width`, `ArgSpec{name, sort}`, `ActionTemplate{action, smt, stateSyms, paramSyms, generatingSym, nowSym, weight}`, `NctModule{templates, exec, mkLabel, labelName, labelArgs, readField, assertionInfo, stateJson}`, `Session.{create, sym!, push, pop, assert, checkSatAssuming, unsatAssumptions, mkEq, mkImp, mkSelector, mkValue, value}`, `Sampler.sample → (Option SampleResult × StdGen)`, `Oracle.runLabel → Outcome`, `Trace.Verdict`, `Conn.{open, send, startReceiver}`, `Minip.Wire.{encode, decode}`, `Shim.{epOfSocket, socketOfEp, outgoing, replayLabels}` are used with these exact names throughout.

## D. Review pass (review-plan skill, 2026-08-21) — findings and fixes applied
| # | Sev. | Finding (plan claimed vs source) | Fix applied |
|---|---|---|---|
| R-1 | Critical | T2.1 built the SMT goal over `State FieldConcreteType`; Veil's own SMT VCs use the abstract representation (`TraceLang.lean`: `State ($fieldAbstractDispatcher …)`, `instAbstractFieldRepresentation`) and `veil_bmc` dsimps `FieldAbstractType` away | goal now over `fieldAbstractDispatcher`; execution keeps `FieldConcreteType` |
| R-2 | Critical | T2.1's tactic prefix omitted the two `try dsimp [Inhabited.default, FieldAbstractType, State.Label.toDomain, State.Label.toCodomain]` passes and the (private) nonempty-inference step of `elabVeilBmc` (`Tactic.lean:1328-1335`, `:380`) | exact sequence minus `veil_smt`; nonempty step documented as unneeded (no uninterpreted sorts) |
| R-3 | Warning | T5.1/T5.2 referenced `Std.Channel.recvSelector`; at v4.28.0 only `Std.CloseableChannel.recvSelector : … → Selector (Option α)` exists (`Std/Sync/Channel.lean:741`) | API corrected, `Option` handled |
| R-4 | Warning | T0.3 probed only `Nat`; Minip's `BitVec 64` parameters also exercise `Label`'s derived `Enumeration` | `ProbeBv64` added with a fallback width |
| R-5 | Warning | T0.6 Step 4 was vague; the marker is one regex (`_shared.py:17`) | exact regex change + test |
| R-6 | Warning | T5.2 did not close the `push` around `bindState`+`sample` | explicit `s.push … s.pop` |
| R-7 | Warning | T6.1 assumed `get_output_patterns` is the core hook (it is defined by the Ivy mixin) | verification grep added |
| R-8 | Warning | T2.1 `sortOf?` was not valid Lean | rewritten with `getAppFnArgs`/`nat?` |
| R-9 | Warning | `#gen_tester` did not enforce D17's leading parameters | explicit check added |
| R-10 | Info | Trace direction was the reverse of Ivy's (`>` generated / `<` received, `_shared.py:19`) | aligned |
| R-11 | Info | Python tests lacked the `unit` marker; manager methods lacked docstrings (CLAUDE.md) | `pytestmark`, docstring rule |
| R-12 | Info | T0.6 Step 5 cited an unverified `rfc9000.yaml:46`; the minip yamls have six `0x7F000001` occurrences each | precise occurrences + discovery grep |
| R-13 | Info | No use of the installed lean-lsp MCP / lean4-skills | Global Constraints bullet; `lean_run_code`/`lean_diagnostic_messages`/`lean_build` steps |
| R-14 | Info | Tester image carries the Mathlib layer | optional slim stage |
| R-15 | Info | T5.3 lacked the `replay`/`outgoing` adapters tying `Shim` to `Loop.run` | added |
Design-level (no change): coupling to ~100 KB of pre-release Veil internals is accepted and pinned (AR-16); three repositories (fork, PANTHER, panther_ivy baseline branch) are coordinated by milestone; the enumeration oracle is now a candidate-list check (C4); verified-correct items are not listed.

## E. Late-arriving background research (delivered after the review) — deltas applied
The nine background agents' reports arrived after the blocking review. They confirm §3.6/§8 and add these facts, now folded into the tasks: Veil's UI modules `include_str` the npm-built widget JS at compile time → `skipWidget` vendors the bundle (T0.2); no `FinEncodable (BitVec n)` instance exists in Veil → remedy pre-planned (T0.3); lean-cvc5 has typed value getters and `blockModelValues` (§3.6, T1.2); cvc5 1.3.2 seeds = `seed` + `sat-random-seed` (MiniSat default) (T1.2); lean-smt's `runQuery` is the canonical in-process parse loop (T1.2); `buildTraceFromModel`'s `st{n}.field` naming convention (T2.1); `#gen_spec` may run SMT at build time outside compile mode (T4.1); Ivy baseline has two more defects — `ping_file.ivy` literal path and x86_64-only `PYTHON_IVY_DIR` (T0.6); the IUT exits after 3 s idle (T6.3, T6.4); lean-cvc5 needs clang/libc++ when no prebuilt artifact matches (T6.2); `load_version` must not copy the Ivy plugin's hard-coded `quic/` path (T6.1). Research-veil's alternative recommendation (depend on Loom, do not fork Veil) is recorded but superseded by decision D3.

## F. Post-approval actions and kickoff prompt
**Immediately after this plan is approved (first actions of the execution session, before T0.1):**
1. Save the plan into the repository: `cp /Users/elniak/.claude/plans/about-implementation-plan-for-spicy-oasis.md $PANTHER/docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md && cd $PANTHER && git add -f docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md && git commit -m "docs: NCT-in-Lean4 spike implementation plan (panther_veil)"` (`docs/` is gitignored, hence `-f`). After T0.1 also copy it to `$FORK/docs/panther/plan.md` so executors working inside the fork have it.
2. Memory: update `~/.claude/projects/-Users-elniak-Documents-Documents-Work-Project-Protocol-Testing-Security-PANTHER-master/memory/nct-lean4-feasibility.md` with decisions D1–D17 and the plan path; write `handoff-2026-08-21-nct-lean4-spike-plan.md` (completed / remaining / exact resume commands / open risks: AR-1 baseline, AR-18 QUIC checkpoint) and add both to `MEMORY.md`.
3. Tick the task checkboxes in the repository copy of the plan as tasks complete; the `~/.claude/plans/` copy is not updated after approval.

**Kickoff prompt for a fresh session** (paste verbatim into a new Claude Code session started in `/Users/elniak/Documents/Documents/Work/Project/Protocol-Testing-Security/PANTHER/master/.claude/worktrees/lean-tester`):

```
You are executing the NCT-in-Lean 4 spike that builds the `panther_veil` PANTHER tester plugin inside the ElNiak/panther-veil fork of Veil. Work in this worktree (branch worktree-lean-tester).

Read first, in this order, before touching anything:
1. docs/superpowers/plans/2026-08-21-nct-lean4-spike-panther-veil.md — Part I is the approved design (decisions D1–D17, verified API surface §3.6, adversarial dispositions §8, review fixes §D/§E); Part II is the task list T0.1–T7.3 with checkboxes. It is the source of truth; do not re-open settled decisions.
2. docs/superpowers/specs/2026-08-20-nct-lean4-feasibility.md §2, §4, §9 (what NCT is and why the spike exists).
3. ~/.claude/projects/-Users-elniak-Documents-Documents-Work-Project-Protocol-Testing-Security-PANTHER-master/memory/nct-lean4-feasibility.md and handoff-2026-08-21-nct-lean4-spike-plan.md.

Explore before executing (report findings, no edits): confirm `~/.elan/bin/lean --version` works and that `elan` will fetch v4.28.0 for the fork; confirm whether panther/plugins/services/testers/panther_veil already exists as a submodule (T0.1 may be done); confirm the lean-lsp MCP responds (`lean_local_search` on any Lean declaration) and that the `lean4` plugin skills are listed; read the plan's Global Constraints and §4.5 port conventions and restate them in one paragraph so I can check your understanding.

Then execute the plan with superpowers:subagent-driven-development: one fresh subagent per task (never named/background agents — use blocking agents that return their result), the task text as its spec, TDD order inside each task, `lake build -KskipWidget=1 <target>` or `lean_diagnostic_messages(<absolute path under the fork>)` as the verification, `git add <explicit paths>` and one commit per task with the message given in the task. Tick the task's checkboxes in the plan file as you go. Use the lean-lsp MCP (`lean_run_code` for the #check probes in T2.1/T3.1/T5.3, `lean_hover_info`/`lean_declaration_file` for API lookups in .lake/packages, `lean_build` once per milestone) and the lean4 skills when editing .lean files.

Milestone gates where you must stop and report with evidence (build output, test output, file paths) before continuing: end of M0 (both probes in T0.3 answered, Ivy baseline exchanging ping/pong or the documented fallback taken), end of M2 (generated template drives the sampler identically to the hand-written one), end of M4b (sampler produces legal minip packets in-process), end of M6 (PANTHER experiment PASS with trace.json analysed), and M7 (memo). Docker and `panther run` steps need the sandbox off — ask me to run them or approve them; never bypass hooks or use --no-verify.

If a task's assumption turns out false (an API name, a Veil internal, a Lean error you cannot resolve in two attempts), stop that task, record the evidence in docs/panther/port-diary.md in the fork, and ask me — do not improvise a different architecture. Start with the exploration report, then T0.1.
```
