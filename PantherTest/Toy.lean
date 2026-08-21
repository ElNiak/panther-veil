import Veil
import Panther.Nct.Instances

/-!
The spike's first `veil module` written to the port convention (plan decision D17): every exported
action leads with `(generating : Bool) (now_ms : BitVec 64)`, and `stepTemplate` below is the
hand-written stand-in for what `#gen_tester` will emit for `step`.

Two spellings here are forced by the toolchain, not chosen; see `docs/panther/port-diary.md`
entries #0c and #1.
-/

-- `generating` and `now_ms` are consumed by the tester runtime, never by an action body, so every
-- action written to the convention is structurally unused-variable-warning-bait.
set_option linter.unusedVariables false

veil module Toy
individual x : Bool
#gen_state
after_init { x := false }

-- `nat_lit` is load-bearing: a plain `64` elaborates to `@OfNat.ofNat ℕ 64 (instOfNatNat 64)`,
-- which `#gen_spec`'s `FinEncodableInjOnly` deriving handler renders back to syntax without `@`,
-- putting `ℕ` in the raw-literal slot. `nat_lit` keeps the width an `Expr.lit`.
action step (generating : Bool) (now_ms : BitVec (nat_lit 64)) (v : BitVec (nat_lit 4)) {
  require v > 3 ∧ v ≠ 7
  x := true
}

action noop (generating : Bool) (now_ms : BitVec (nat_lit 64)) { pure () }

invariant [trivial] True
#gen_spec
end Toy

namespace PantherTest.Toy

/-- Hand-written stand-in for what `#gen_tester` will emit for `Toy.step`: the pre-state field,
the two convention parameters, the free parameter, and the action's `require` as an assertion. -/
def stepTemplate : String :=
  "(set-logic ALL)\n(declare-const Toy_x Bool)\n(declare-const step_generating Bool)\n\
   (declare-const step_now_ms (_ BitVec 64))\n(declare-const step_v (_ BitVec 4))\n\
   (assert (and (bvugt step_v #x3) (distinct step_v #x7)))"

end PantherTest.Toy
