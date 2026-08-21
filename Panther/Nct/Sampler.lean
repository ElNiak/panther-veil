import Panther.Nct.Smt.Session

namespace Panther.Nct

/-- One accepted proposal: the parameter values the solver committed to, and how many times a
member of the unsat core had to be retracted before it did. -/
structure SampleResult where
  values : Array Value
  relaxations : Nat
deriving Repr

/-- Ivy `gen::randomize`: a uniformly random inhabitant of `sort`, ignoring the action's
precondition — legality is the solver's job, not the proposal's. -/
def randomValue (sort : ArgSort) (gen : StdGen) : Value × StdGen :=
  match sort with
  | .bv w => let (n, g) := randNat gen 0 (2 ^ w - 1); (.bv w n, g)
  | .bool => let (n, g) := randNat gen 0 1; (.bool (n == 1), g)
  | .enum c => let (n, g) := randNat gen 0 (c - 1); (.enum n, g)

/-- Ivy `gen::solve`: propose random values as retractable assumptions; on unsat drop a
uniformly random member of the unsat core and retry; an empty core means "disabled". -/
partial def Sampler.sample (s : Smt.Session) (params : Array ArgSpec) (gen : StdGen)
    : IO (Option SampleResult × StdGen) := do
  s.push
  let mut gen := gen
  let mut assumptions : Array cvc5.Term := #[]
  for h : i in [0:params.size] do
    let p := params[i]
    let (v, g') := randomValue p.sort gen
    gen := g'
    let x ← s.sym! p.name
    let sel ← s.mkSelector s!"__sel_{i}"
    s.assert (← s.mkImp sel (← s.mkEq x (← s.mkValue v)))
    assumptions := assumptions.push sel
  let mut relax := 0
  let mut result : Option SampleResult := none
  repeat
    let r ← s.checkSatAssuming assumptions
    if r.isSat then
      let mut vals : Array Value := #[]
      for p in params do
        vals := vals.push (← s.value (← s.sym! p.name))
      result := some { values := vals, relaxations := relax }
      break
    else if r.isUnsat then
      let core ← s.unsatAssumptions
      if core.isEmpty then break
      let (k, g') := randNat gen 0 (core.size - 1)
      gen := g'
      let victim := core[k]!
      assumptions := assumptions.filter (fun t => t != victim)
      relax := relax + 1
    else
      break
  s.pop
  return (result, gen)

end Panther.Nct
