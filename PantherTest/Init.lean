import PantherTest.Toy
import PantherTest.MinipTemplates

/-!
`NctModule.init` runs the module's own `after_init` (D18); it must agree with the hand-written
`initState` the M4b tests use, field for field, and with `Toy`'s `x := false`.
-/

/-- info: toy-init some false; minip-init-matches true -/
#guard_msgs in
#eval show IO Unit from do
  let toy := (Toy.nctModule.init {}).map (·.x)
  let th := PantherTest.MinipTemplates.th
  let minip := Minip.nctModule.init th
  let agrees := minip.map fun s =>
    (Minip.nctModule.stateJson s).compress ==
      (Minip.nctModule.stateJson PantherTest.MinipTemplates.initState).compress
  IO.println s!"toy-init {repr toy}; minip-init-matches {agrees.getD false}"
