import Panther.Nct.Enumerate
import Panther.Nct.Sampler
import PantherTest.Sampler
open Panther.Nct Panther.Nct.Smt

/-!
The T3.3 gate: enumeration and sampling must agree on `Toy.step`.

`Toy.step`'s `require v > 3 ∧ v ≠ 7` is `bvugt`, so eleven of the sixteen inhabitants of
`BitVec 4` are legal — 4, 5, 6 and 8–15. The set is not written out again here: it is
`(List.range 16).filter allowed`, the predicate `PantherTest/Sampler.lean` already samples
against, so the two tests cannot drift apart. (Task T3.3's brief says twelve; that is an
arithmetic slip in the brief, corrected by ruling R19.)
-/

namespace PantherTest.Enumerate

/-- Every inhabitant of `BitVec 4`, as a `Toy.step` label. The `generating`/`now_ms` arguments are
`true`/`0` because that is what the sampling loop below hands `nctModule.mkLabel`: labels differing
from the candidates in those fields alone would fail every membership test. -/
def candidates : List Toy.Label :=
  (List.range 16).map (fun v => Toy.Label.step true 0 (BitVec.ofNat 4 v))

/-- The candidates Veil's extracted `step` accepts from the initial state. -/
def enabledLabels : List Toy.Label :=
  Panther.Nct.Enumerate.enabled Toy.nctModule {} ⟨false⟩ candidates

/-- The `v` of a `Toy.Label`, or `none` for a label of another action. -/
def stepValue : Toy.Label → Option Nat
  | .step _ _ v => some v.toNat
  | _ => none

end PantherTest.Enumerate

open PantherTest.Enumerate

/-- info: enabled 11; set true; sampled-enabled true; distinct 11 -/
#guard_msgs in
#eval show IO Unit from do
  let template := Toy.step.template
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm template.smt 42
  let mut gen := mkStdGen 42
  let mut drawn : List Nat := []
  let mut allEnabled := true
  for _ in [0:100] do
    let (r, g) ← Sampler.sample s template.paramSyms gen
    gen := g
    let some res := r | throw <| IO.userError "expected a sample"
    let some l := Toy.nctModule.mkLabel "step" true 0 res.values
      | throw <| IO.userError "mkLabel rejected a sampled label"
    allEnabled := allEnabled && enabledLabels.contains l
    drawn := (stepValue l).getD 16 :: drawn
  let enabledSet := enabledLabels.filterMap stepValue
  let expected := (List.range 16).filter allowed
  IO.println <|
    s!"enabled {enabledLabels.length}; set {enabledSet == expected}; " ++
    s!"sampled-enabled {allEnabled}; distinct {(distinctSorted drawn).length}"
