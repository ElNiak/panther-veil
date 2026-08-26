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
  /-- (SMT symbol, state field name, sort) for every pre-state field of the module, whether or not
  the assertion mentions it; `smt` declares them all, so all of them are bindable (ruling R24). -/
  stateSyms : Array (String × String × ArgSort)
  /-- (SMT symbol, theory field name, sort) for every immutable of the module, on the same
  all-fields terms as `stateSyms`. The theory is constant for a whole run, so a session binds these
  once at startup rather than re-binding them per sample (ruling R32). -/
  theorySyms : Array (String × String × ArgSort) := #[]
  /-- Free parameters in declaration order (after `generating`/`now_ms`). -/
  paramSyms : Array ArgSpec
  generatingSym : String
  nowSym : String
  weight : Float := 1.0
deriving Repr, Inhabited

/-- Everything the generic runtime needs from one Veil module. -/
structure NctModule (ρ σ κ : Type) where
  templates : Array ActionTemplate
  /-- The state `after_init` leaves under a theory, or `none` if the initializer has no successful
  outcome. Emitted from Veil's own extracted initializer (`M.initializer.ext.extracted`), never
  hand-copied: the type default zeroes every field and is not the initial state (diary #6). -/
  init : ρ → Option σ
  exec : κ → ρ → σ → List (Veil.ExecutionOutcome Int σ)
  mkLabel : String → Bool → BitVec 64 → Array Value → Option κ
  labelName : κ → String
  labelArgs : κ → String
  readField : σ → String → Option Value
  readTheoryField : ρ → String → Option Value
  assertionInfo : Int → Option String
  stateJson : σ → Lean.Json

end Panther.Nct
