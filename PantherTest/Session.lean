import Panther.Nct.Smt.Session
open Panther.Nct Panther.Nct.Smt

/-- info: sat 4 5 -/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n\
     (assert (bvugt x #x3))\n(assert (distinct x #x7))\n(assert (= x #x5))"
  let r ← s.checkSatAssuming #[]
  let v ← s.value (← s.sym! "x")
  match v with
  | .bv w n => IO.println s!"{if r.isSat then "sat" else "unsat"} {w} {n}"
  | _ => IO.println "bad value"

/--
error: template command failed: (error "Cannot bind x to symbol of type (_ BitVec 4), maybe the symbol has already been defined?")

template:
(set-logic QF_BV)
(declare-const x (_ BitVec 4))
(declare-const x (_ BitVec 4))
-/
#guard_msgs in
#eval show IO Unit from do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let _ ← Session.create tm
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 4))\n(declare-const x (_ BitVec 4))"
  pure ()
