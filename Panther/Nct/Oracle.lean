import Panther.Nct.Types

/-!
# The oracle over Veil's executable semantics

`Oracle.runLabel` collapses the outcomes one label produces under `NctModule.exec` into the single
verdict the tester runtime acts on. `#gen_tester` extracts every action in *internal* mode
(`Panther/Nct/Elab/GenTester.lean`, `extractInternalMode`), so a violated `require` — or a body
`assert` — surfaces as `Veil.ExecutionOutcome.assertionFailure exId st` instead of silently pruning
the execution, and `NctModule.assertionInfo` resolves `exId` to `"<action>:<line>:<column>"`.
-/

namespace Panther.Nct.Oracle

/-- The spec's verdict on replaying one label from one pre-state. -/
inductive Outcome (σ : Type) where
  /-- The label was enabled; `st` is the post-state the spec commits to. -/
  | ok (st : σ)
  /-- The label violated the assertion `exId`, in the state `st` reached at the point of failure. -/
  | violation (exId : Int) (st : σ)
  /-- The label produced no outcome at all — every extracted path diverged. -/
  | noSuccess

/-- Replays `l` against the spec of `M` from pre-state `st` under theory `th`.

A success anywhere in the outcome list wins: a nondeterministic action is enabled as soon as one of
its paths completes, and only when none does is the first assertion failure the counter-example to
report. -/
def runLabel (M : NctModule ρ σ κ) (l : κ) (th : ρ) (st : σ) : Outcome σ :=
  let outs := M.exec l th st
  match outs.find? (·.isSuccess) with
  | some (.success st') => .ok st'
  | _ =>
    match outs.find? (·.isAssertionFailure) with
    | some (.assertionFailure e s) => .violation e s
    | _ => .noSuccess

end Panther.Nct.Oracle
