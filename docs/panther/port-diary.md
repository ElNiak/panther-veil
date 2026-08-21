# Port diary — Ivy NCT specs to Veil

Running log of every construct that did not port one-to-one from the Ivy models to Veil, so the
spike's conclusions stay traceable to the evidence that produced them.

| # | Ivy construct | Veil construct / gap | Evidence |
|---|---|---|---|
| 0 | Action parameter of an unbounded numeric sort (`nat`) | **Not supported.** A `veil module` action parameter type must have `Veil.Enumeration` and `Veil.FinEncodableInjOnly` instances, because `#gen_spec` derives both for the module's generated `Label` inductive. `Nat` has neither. Convention for the port: action parameters range over a **small** finite domain — `Bool` or a small enum — never `Nat`, and (per #0b) not a wide bitvector either. | `PantherTest/ProbeNatEnumeration.lean` module `ProbeNat`, outcome frozen with `#guard_msgs` |
| 0b | Action parameter of a fixed-width numeric sort (`bv[64]`, e.g. `now_ms`) | **Rejected when written inline as `BitVec 64`**, for a reason unrelated to instance availability: Veil's `FinEncodableInjOnly` deriving handler converts each constructor field's type `Expr` back to `Syntax` with `typeExprToSyntax`, which handles `.const`/`.app`/`.fvar`/`.mdata`/`.sort` but **not `.lit`** — and the `64` in `BitVec 64` is a raw `Nat` literal. Wrapping the width in a type abbreviation (`abbrev Bv64 := BitVec 64`) makes the field type a `.const` and `#gen_spec` succeeds — **but the resulting `Label` has cardinality `2 ^ 64`, which the concrete model checker allocates eagerly, so that workaround is not usable.** See "The real constraint" below. | `Veil/Frontend/DSL/State/Types.lean:768-783`; `Veil/Core/Tools/ModelChecker/Concrete/Core.lean:102-125`; `PantherTest/ProbeNatEnumeration.lean` module `ProbeBv64`, outcome frozen with `#guard_msgs` |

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

Four further measurements (temporary probe modules, not committed):

1. `BitVec 32` fails identically — `typeExprToSyntax: unsupported expression kind 32`. **The
   planned fallback of narrowing `now_ms` to `BitVec 32` therefore cannot work**; width is not the
   variable.
2. `abbrev Bv64 := BitVec 64` used as the parameter type elaborates cleanly, in 2.6 s, with no
   blow-up from `Enumeration (BitVec 64)`'s `List.finRange (2 ^ 64)` (that list is a definition and
   is never forced during `#gen_spec`).
3. The abbrev path *does* require `Panther/Nct/Instances.lean`: with the import removed, the same
   module fails with `failed to synthesize instance of type class` (×2). The instance is load-bearing
   for the working path, which is why it is committed.
4. **But the abbrev path is a trap.** `#eval FinEncodableInjOnly.card (κ := ProbeAbbrev.Label)` on
   that same module prints `18446744073709551616`, i.e. `2 ^ 64`. Veil's explicit-state model
   checker selects `ActionStatUpdate` on the module's `Label`
   (`Veil/Core/Tools/ModelChecker/Concrete/Core.lean:102-125`), and both high-priority instances
   materialise the label space eagerly: `empty := Array.replicate instf.card default` and
   `empty := Vector.replicate instf.card default`. A `2 ^ 64`-element allocation is not a slow
   path, it is an immediate out-of-memory.

## The real constraint on action-parameter types

The syntax gap in #0b is the shallow problem; the cardinality is the deep one. Every `veil module`
unconditionally derives `Veil.Enumeration` and `Veil.FinEncodableInjOnly` for its `Label`
(`Veil/Frontend/DSL/Module/Util/Assemble.lean:156`), and the derived `card` is the product of the
cards of all action-parameter types. So each action parameter multiplies the size of an array the
model checker allocates up front, and `Enumeration.allValues` — a `List` of that same length — is
walked by `dump`. There is no HashMap fallback to escape to: that instance
(`Core.lean:128`, `priority := low`) is only reachable for a `κ` *without* `FinEncodableInjOnly`,
and `Label` always has one.

Consequence: **action parameters must range over a small finite domain.** `Bool` and small enums
qualify. `BitVec 64` does not, and neither does `BitVec 32` — under any of the workarounds, because
the workarounds only address how the type is spelled, not how large it is.

Ways forward, to be decided before the spec port begins:

- **Recommended: keep wide values out of action signatures.** Pass `now_ms` (and any other wide
  value) as module state written by a narrow-domain action, or key the action on a small enum slot
  and hold the wide value as a function of it. This mirrors the Ivy-side finding already recorded in
  the PANTHER memory (`feedback_ivy_relation_over_interpreted_sort_freezes_generation`), where a
  `bv[16]`-indexed relation froze generation and a 4-value enum slot fixed it. The same shape of fix
  applies here for the same reason.
- **Type-abbreviation convention.** Declaring `abbrev Bv64 := BitVec 64` and porting against that
  name makes `#gen_spec` elaborate, but per measurement 4 it leaves the model checker unusable. Only
  viable if the spike never runs the concrete model checker (SMT-only verification).
- **Narrowing the width.** Measured dead at `BitVec 32` for the syntax reason, and would still be
  `2 ^ 32` labels even if the syntax were fixed. Not an option.
- **Patch `typeExprToSyntax`.** Adding a `.lit` case at `Veil/Frontend/DSL/State/Types.lean:783`
  would accept inline `BitVec 64`, but it touches upstream `Veil/` code, which this spike's ground
  rules exclude — and it only removes the syntax gap, not the cardinality blow-up.
