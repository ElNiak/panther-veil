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
  executable `NextAct.extracted` path. None of them materialise the label space.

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
