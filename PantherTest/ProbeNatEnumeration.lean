import Veil
import Panther.Nct.Instances

/-!
Probe A (task T0.3): which action-parameter types can a `veil module` carry?

Both `#gen_spec` calls below are expected to fail; `#guard_msgs` pins the exact diagnostics so a
regression (or an upstream fix) shows up as a build failure. `Panther.Nct.Instances` is imported
deliberately: it proves the `BitVec` failure is *not* a missing `Veil.FinEncodable` instance.
See `docs/panther/port-diary.md` entries #0 and #0b.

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
/-- error: typeExprToSyntax: unsupported expression kind 64 -/
#guard_msgs in
#gen_spec
end ProbeBv64
