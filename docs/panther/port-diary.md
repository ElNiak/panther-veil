# Port diary — Ivy NCT specs to Veil

Running log of every construct that did not port one-to-one from the Ivy models to Veil, so the
spike's conclusions stay traceable to the evidence that produced them.

| # | Ivy construct | Veil construct / gap | Evidence |
|---|---|---|---|
| 0 | Action parameter of an unbounded numeric sort (`nat`) | **Not supported.** A `veil module` action parameter type must have `Veil.Enumeration` and `Veil.FinEncodableInjOnly` instances, because `#gen_spec` derives both for the module's generated `Label` inductive. `Nat` has neither. Convention for the port: action parameters are `Bool`, an enum, or a bitvector *via a named `abbrev`* (see #0b) — never `Nat`. | `PantherTest/ProbeNatEnumeration.lean` module `ProbeNat`, outcome frozen with `#guard_msgs` |
| 0b | Action parameter of a fixed-width numeric sort (`bv[64]`, e.g. `now_ms`) | **Rejected when written inline as `BitVec 64`**, for a reason unrelated to instance availability: Veil's `FinEncodableInjOnly` deriving handler converts each constructor field's type `Expr` back to `Syntax` with `typeExprToSyntax`, which handles `.const`/`.app`/`.fvar`/`.mdata`/`.sort` but **not `.lit`** — and the `64` in `BitVec 64` is a raw `Nat` literal. Wrapping the width in a type abbreviation (`abbrev Bv64 := BitVec 64`) makes the field type a `.const` and `#gen_spec` succeeds. | `Veil/Frontend/DSL/State/Types.lean:768-783`; `PantherTest/ProbeNatEnumeration.lean` module `ProbeBv64`, outcome frozen with `#guard_msgs` |

## Entry #0 — `Nat` action parameter

`#gen_spec` fails with three errors, all at the `#gen_spec` command:

```
error: failed to synthesize instance of type class
  Enumeration ℕ
error: failed to synthesize instance of type class
  FinEncodableInjOnly ℕ        (reported twice)
```

Each carries a `Hint: Adding the command `deriving instance Veil.Enumeration for Nat` …`. The hint
is a dead end for `Nat`: the derived instances enumerate the type, and `Nat` is infinite. AR-8 is
confirmed — an unbounded numeric action parameter cannot be ported directly.

## Entry #0b — `BitVec 64` action parameter, and the remedy that did *not* fix it

`#gen_spec` fails with a single error:

```
error: typeExprToSyntax: unsupported expression kind 64
```

The pre-planned remedy — supplying the missing `Veil.FinEncodable (BitVec n)` instance, since Veil
ships only `Veil.Enumeration (BitVec n)` (`Veil/Frontend/Std.lean:257`) — was implemented as
`Panther/Nct/Instances.lean` and **does not change this outcome**. The instance compiles and is
correct, but the failure happens earlier, while the deriving handler renders the field type back to
syntax, so no instance is ever looked up.

Three further measurements (temporary probe modules, not committed):

1. `BitVec 32` fails identically — `typeExprToSyntax: unsupported expression kind 32`. **The
   planned fallback of narrowing `now_ms` to `BitVec 32` therefore cannot work**; width is not the
   variable.
2. `abbrev Bv64 := BitVec 64` used as the parameter type elaborates cleanly, in 2.6 s, with no
   blow-up from `Enumeration (BitVec 64)`'s `List.finRange (2 ^ 64)` (that list is a definition and
   is never forced during `#gen_spec`).
3. The abbrev path *does* require `Panther/Nct/Instances.lean`: with the import removed, the same
   module fails with `failed to synthesize instance of type class` (×2). The instance is load-bearing
   for the working path, which is why it is committed.

Two ways forward, to be decided before the spec port begins:

- **Type-abbreviation convention (no upstream change).** Declare every bitvector width used by an
  action parameter as an `abbrev` in `Panther/Nct/`, and require the port to use those names.
- **Patch `typeExprToSyntax`.** Adding a `.lit` case at `Veil/Frontend/DSL/State/Types.lean:783`
  would accept inline `BitVec 64`, but it touches upstream `Veil/` code, which this spike's ground
  rules exclude.
