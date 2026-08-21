import Lean.Data.Json
import Veil.Core.Tools.ModelChecker.ExecutionOutcome

namespace Panther.Nct

/-- The SMT sort of an action parameter or state field. -/
inductive ArgSort where
  | bv (width : Nat)
  | bool
  | enum (card : Nat)
deriving Repr, BEq, Inhabited

/-- A concrete value sampled from, or read back through, the SMT bridge. -/
inductive Value where
  | bv (width : Nat) (val : Nat)
  | bool (b : Bool)
  | enum (idx : Nat)
deriving Repr, BEq, Inhabited

/-- One named, sorted parameter of an `ActionTemplate`. -/
structure ArgSpec where
  name : String
  sort : ArgSort
deriving Repr, Inhabited

/-- One exported action's sampling template, emitted by `#gen_tester`. -/
structure ActionTemplate where
  action : String
  /-- SMT-LIB2 text: `set-logic`, declarations, assertions; no `check-sat`. -/
  smt : String
  /-- (SMT symbol, state field name, sort) for every pre-state field the template mentions. -/
  stateSyms : Array (String × String × ArgSort)
  /-- Free parameters in declaration order (after `generating`/`now_ms`). -/
  paramSyms : Array ArgSpec
  generatingSym : String
  nowSym : String
  weight : Float := 1.0
deriving Repr, Inhabited

/-- Everything the generic runtime needs from one Veil module. -/
structure NctModule (ρ σ κ : Type) where
  templates : Array ActionTemplate
  exec : κ → ρ → σ → List (Veil.ExecutionOutcome Int σ)
  mkLabel : String → Bool → BitVec 64 → Array Value → Option κ
  labelName : κ → String
  labelArgs : κ → String
  readField : σ → String → Option Value
  assertionInfo : Int → Option String
  stateJson : σ → Lean.Json

end Panther.Nct
