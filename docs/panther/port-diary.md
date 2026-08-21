# Port diary — Ivy NCT specs to Veil

Running log of every construct that did not port one-to-one from the Ivy models to Veil, so the
spike's conclusions stay traceable to the evidence that produced them.

| # | Ivy construct | Veil construct / gap | Evidence |
|---|---|---|---|
| 0 | Action parameter of an unbounded numeric sort (`nat`) | **Not supported.** A `veil module` action parameter type must have `Veil.Enumeration` and `Veil.FinEncodableInjOnly` instances, because `#gen_spec` derives both for the module's generated `Label` inductive. `Nat` has neither, and cannot (both instances enumerate the type); convention: BitVec/Bool/enum parameters only (never `Nat`, `UInt8`, `Option`, or a structure). | `PantherTest/ProbeNatEnumeration.lean` module `ProbeNat`, outcome frozen with `#guard_msgs` |
| 0b | Action parameter of a fixed-width numeric sort (`bv[64]`, e.g. `now_ms`) | **Supported inline as `BitVec 64`** since the fork's fix to `typeExprToSyntax` (decision R13 below); before it, every inline `BitVec k` was rejected for a syntactic reason, at any `k`. Requires `Veil.FinEncodable (BitVec n)`, which upstream Veil does not ship — supplied by `Panther/Nct/Instances.lean`. Separately, and *independently of how the type is spelled*, `Label`'s cardinality is the product of its parameters' cardinalities: `2 ^ 64` for a single `BitVec 64` parameter. That bounds which **tools** apply, not which types are legal. | `PantherTest/ProbeNatEnumeration.lean` module `ProbeBv64` (`#gen_spec` bare, label card pinned by `#guard_msgs in #eval`); `Veil/Frontend/DSL/State/Types.lean` `typeExprToSyntax`; `Veil/Core/Tools/ModelChecker/Concrete/Core.lean:105`, `:118` |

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
