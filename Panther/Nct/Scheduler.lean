/-!
# The action scheduler (Ivy parity)

One draw of Ivy's randomized test loop: a weighted choice over the exported actions against a
constant idle branch (`ivy_to_cpp.py:7828-7900`). The scheduler is pure — it knows nothing about
enabledness, so a drawn action that turns out to be disabled is the caller's business to redraw.
-/

namespace Panther.Nct.Scheduler

/-- Ivy's constant weight for the wait branch (`ivy_to_cpp.py:7828-7900`). -/
def idleWeight : Float := 5.0

/-- One Ivy draw: `r ∈ [0, Σ weights + idleWeight)`; `some i` picks action `i` by cumulative
weight, `none` is the wait branch. A disabled action is the caller's business — it redraws.

Args:
  weights: one weight per exported action, in `NctModule.templates` order.
  gen: the run's PRNG.

Returns:
  the drawn action index (or `none` for the wait branch) and the advanced PRNG.
-/
def draw (weights : Array Float) (gen : StdGen) : Option Nat × StdGen :=
  let total := weights.foldl (· + ·) 0.0 + idleWeight
  let (n, gen) := randNat gen 0 999999
  let r := n.toFloat / 1000000.0 * total
  let pick := Id.run do
    let mut acc := 0.0
    for i in [0:weights.size] do
      acc := acc + weights[i]!
      if r < acc then return some i
    return none
  (pick, gen)

end Panther.Nct.Scheduler
