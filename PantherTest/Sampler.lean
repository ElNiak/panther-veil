import Panther.Nct.Sampler
import PantherTest.Toy
open Panther.Nct Panther.Nct.Smt

/-- The legal values of `Toy.step`'s `v`: `bvugt v #x3` and `v ≠ 7`, i.e. 4, 5, 6, 8–15 — eleven
of the sixteen inhabitants of `BitVec 4`. -/
def allowed (n : Nat) : Bool := n > 3 && n != 7

/-- Draw `count` values for `Toy.step`'s `v` from one session, threading the PRNG. -/
def runSamples (seed : Nat) (count : Nat) : IO (List Nat) := do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm PantherTest.Toy.stepTemplate seed
  let mut gen := mkStdGen seed
  let mut out : List Nat := []
  for _ in [0:count] do
    let (r, g) ← Sampler.sample s #[{ name := "step_v", sort := .bv 4 }] gen
    gen := g
    match r with
    | some { values := #[.bv _ n], .. } => out := n :: out
    | _ => throw <| IO.userError "expected a sample"
  return out.reverse

/-- The distinct values drawn, ascending. -/
def distinctSorted (xs : List Nat) : List Nat :=
  (xs.foldl (fun (acc : List Nat) n => if acc.contains n then acc else n :: acc) []).mergeSort

/-- info: all-legal true; distinct 11; covered-all true; deterministic true -/
#guard_msgs in
#eval show IO Unit from do
  let a ← runSamples 42 200
  let b ← runSamples 42 200
  let seen := distinctSorted a
  IO.println <| s!"all-legal {a.all allowed}; distinct {seen.length}; " ++
    s!"covered-all {seen == (List.range 16).filter allowed}; deterministic {a == b}"

/-- info: disabled true -/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm "(set-logic ALL)\n(declare-const y (_ BitVec 2))\n\
    (assert (bvugt y #b11))"
  let (r, _) ← Sampler.sample s #[{ name := "y", sort := .bv 2 }] (mkStdGen 1)
  IO.println s!"disabled {r.isNone}"

-- Unguarded on purpose: the wall-clock number varies per machine, and the build log is where the
-- port diary's latency entry is read from.
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm PantherTest.Toy.stepTemplate 42
  let mut gen := mkStdGen 42
  let mut relaxations := 0
  let t0 ← IO.monoMsNow
  for _ in [0:1000] do
    let (r, g) ← Sampler.sample s #[{ name := "step_v", sort := .bv 4 }] gen
    gen := g
    match r with
    | some res => relaxations := relaxations + res.relaxations
    | none => throw <| IO.userError "expected a sample"
  let t1 ← IO.monoMsNow
  IO.println <| s!"latency {t1 - t0}ms / 1000 samples = {(t1 - t0).toFloat / 1000.0} ms/sample; " ++
    s!"relaxations {relaxations}"
