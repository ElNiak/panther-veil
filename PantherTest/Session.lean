import Panther.Nct.Smt.Session
open Panther.Nct Panther.Nct.Smt

/-- info: sat 5 -/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n\
     (assert (bvugt x #x3))\n(assert (distinct x #x7))\n(assert (= x #x5))"
  let r ← s.checkSatAssuming #[]
  let v ← s.value (← s.sym! "x")
  match v with
  | .bv _ n => IO.println s!"{if r.isSat then "sat" else "unsat"} {n}"
  | _ => IO.println "bad value"
