import Veil
import Panther.Nct.Instances

/-!
Probe A (task T0.3): which action-parameter types can a `veil module` carry?

Two independent constraints govern the answer, and this file pins one measurement for each.

* **Spelling.** `#gen_spec` derives `Veil.Enumeration` and `Veil.FinEncodableInjOnly` for the
  module's generated `Label` inductive, and the deriving handler must render each label field's
  type back to syntax. `ProbeNat` pins the outcome for `Nat`: rejected, because neither instance
  exists (and cannot — `Nat` is infinite). `ProbeBv64` pins the outcome for an inline `BitVec 64`
  on a `Label` with one constructor of one field, and `ProbeBvArity` pins it on the shape that
  actually forces the field type to be rendered: two actions, one of them with three fields.
  Both are accepted only since `typeExprToSyntax` learned to emit numerals — the raw-literal half
  of that fix left the `OfNat.ofNat` half broken, which no single-parameter probe could expose
  (diary #0c). Elaborating them needs `Veil.FinEncodable (BitVec n)`, which upstream Veil does not
  ship — hence the deliberate import of `Panther.Nct.Instances`, without which this file no longer
  compiles.
* **Cardinality.** `Label`'s derived `card` is the product of its parameters' cardinalities, and
  Veil's *concrete* model checker allocates an array of that size eagerly. The `#eval` below pins
  `ProbeBv64.Label`'s card at `2 ^ 64`, which is what puts concrete `#model_check` out of scope for
  any module with a wide parameter. Symbolic tools (`#gen_spec`, `sat trace`) and the executable
  `NextAct.extracted` path are unaffected.

See `docs/panther/port-diary.md` entries #0, #0b and #0c for the full record.

The `Hint:` lines exceed the project's 100-column limit because `#guard_msgs` compares the
docstring against the compiler's message verbatim; rewrapping them would break the guard.
-/

veil module ProbeNat
individual x : Bool
#gen_state
after_init { x := false }
action step (n : Nat) {
  require n < 3
  x := true
}
invariant [trivial] True
/--
error: failed to synthesize instance of type class
  Enumeration ℕ

Hint: Adding the command `deriving instance Veil.Enumeration for Nat` may allow Lean to derive the missing instance.
---
error: failed to synthesize instance of type class
  FinEncodableInjOnly ℕ

Hint: Adding the command `deriving instance Veil.FinEncodableInjOnly for Nat` may allow Lean to derive the missing instance.
---
error: failed to synthesize instance of type class
  FinEncodableInjOnly ℕ

Hint: Adding the command `deriving instance Veil.FinEncodableInjOnly for Nat` may allow Lean to derive the missing instance.
-/
#guard_msgs in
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

/-- info: 18446744073709551616 -/
#guard_msgs in
#eval Veil.FinEncodableInjOnly.card (κ := ProbeBv64.Label)

veil module ProbeBvArity
individual z : Bool
#gen_state
after_init { z := false }

action wide (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4) {
  require v > 3 ∧ now_ms > 0
  z := generating
}

action narrow (generating : Bool) (now_ms : BitVec 64) {
  require now_ms > 0
  z := generating
}

invariant [trivial] True
#gen_spec
end ProbeBvArity
