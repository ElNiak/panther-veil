import Veil
import Panther.Nct.Instances
import Panther.Nct.Elab.GenTester

/-!
The spike's first `veil module` written to the port convention (plan decision D17): every exported
action leads with `(generating : Bool) (now_ms : BitVec 64)`, and `stepTemplate` below is the
hand-written stand-in for what `#gen_tester` will emit for `step`.

`#gen_tester [step, noop]` sits inside the module block, after `#gen_spec`: the module registry
`Veil.getCurrentModule` reads does not survive `end Toy`, so there is no way to invoke the command
from the test file that consumes its output (`PantherTest/GenTester.lean`). See the port diary's
"Rejected" list under entry #6.

One spelling here is forced by the toolchain, not chosen: an action with an empty body must be
written `{ pure () }`, since Veil's `procedureDefinition` wraps a `doSeq` and a `doSeq` cannot be
empty. See `docs/panther/port-diary.md` entry #3; entry #0c records why the widths are plain again.
-/

-- `generating` and `now_ms` are consumed by the tester runtime, never by an action body, so every
-- action written to the convention is structurally unused-variable-warning-bait.
set_option linter.unusedVariables false

veil module Toy
individual x : Bool
#gen_state
after_init { x := false }

action step (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4) {
  require v > 3 ∧ v ≠ 7
  x := true
}

action noop (generating : Bool) (now_ms : BitVec 64) { pure () }

invariant [trivial] True
#gen_spec
#gen_tester [step, noop]
end Toy

namespace PantherTest.Toy

/-- Hand-written stand-in for what `#gen_tester` will emit for `Toy.step`: the pre-state field,
the two convention parameters, the free parameter, and the action's `require` as an assertion. -/
def stepTemplate : String :=
  "(set-logic ALL)\n(declare-const Toy_x Bool)\n(declare-const step_generating Bool)\n\
   (declare-const step_now_ms (_ BitVec 64))\n(declare-const step_v (_ BitVec 4))\n\
   (assert (and (bvugt step_v #x3) (distinct step_v #x7)))"

end PantherTest.Toy
