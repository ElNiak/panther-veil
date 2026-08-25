import Panther.Nct.Oracle
import PantherTest.Toy
open Panther.Nct

/-!
The T3.1 gate: the oracle's verdict on the two labels whose raw outcomes
`PantherTest/GenTester.lean` already pins — a legal `Toy.step`, and one violating its
`require v > 3 ∧ v ≠ 7`. The post-state is printed next to the constructor, so `ok` cannot pass
while handing back the pre-state.

`noSuccess` is unreachable on `Toy`: every action terminates, so no extraction of it yields
`divergence` or an empty outcome list.
-/

/-- info: ok true; post-state x=true; violation true -/
#guard_msgs in
#eval show IO Unit from do
  let th : Toy.Theory := {}
  let st : Toy.State Toy.FieldConcreteType := ⟨false⟩
  let good := Oracle.runLabel Toy.nctModule (.step true 0 5) th st
  let bad := Oracle.runLabel Toy.nctModule (.step true 0 2) th st
  let post := match good with | .ok s => s.x | _ => false
  IO.println <| s!"ok {good matches .ok _}; post-state x={post}; " ++
    s!"violation {bad matches .violation _ _}"
