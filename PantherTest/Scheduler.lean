import Panther.Nct.Scheduler

/-!
The scheduler's only claim: `Scheduler.draw` reproduces Ivy's weighted choice
(`ivy_to_cpp.py:7828-7900`). Four unit-weight actions against the constant `idleWeight = 5.0` put
the idle branch at `5/9` and each action at `1/9`; 10 000 draws from a fixed seed pin both to
within two percentage points, which is wide enough that the band does not depend on the PRNG and
narrow enough to reject a wrong `idleWeight` (at `4.0` the idle share would be `1/2`, off by
`0.056`).
-/

open Panther.Nct

/-- info: idle-in-band true actions-in-band true -/
#guard_msgs in
#eval show IO Unit from do
  let mut gen := mkStdGen 7
  let mut counts : Array Nat := #[0, 0, 0, 0, 0]   -- index 4 = idle branch
  for _ in [0:10000] do
    let (d, g) := Scheduler.draw #[1, 1, 1, 1] gen
    gen := g
    let k := d.getD 4
    counts := counts.set! k (counts[k]! + 1)
  let freq (k : Nat) : Float := counts[k]!.toFloat / 10000.0
  let inBand (x target : Float) : Bool := decide ((x - target).abs < 0.02)
  let idleOk := inBand (freq 4) (5.0 / 9.0)
  let actionsOk := (List.range 4).all fun k => inBand (freq k) (1.0 / 9.0)
  IO.println s!"idle-in-band {idleOk} actions-in-band {actionsOk}"
