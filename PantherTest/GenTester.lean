import Panther.Nct.Sampler
import PantherTest.Sampler
open Panther.Nct Panther.Nct.Smt

/-!
The M2 gate (task T2.2): `#gen_tester`'s output, pinned four ways.

* **Snapshot** — the SMT-LIB text and the metadata emitted for `Toy.step` and `Toy.noop`, verbatim.
  The invocation itself lives in `PantherTest/Toy.lean`, inside the module block: the registry
  `Veil.getCurrentModule` reads does not survive `end Toy` (port diary entry #6, "Rejected").
* **Equivalence** — the generated template drives `Sampler.sample` to exactly the value set the
  hand-written `PantherTest.Toy.stepTemplate` drives it to, which is the claim M2 gates on. The
  sampler is driven by `Toy.step.template.paramSyms`, not by a hand-copied `ArgSpec`, so the test
  exercises the emitted metadata rather than a coincidence between two hand-written arrays.
* **Replay semantics** — `nctModule.exec` on a label violating `step`'s `require` reports an
  assertion failure with a resolvable id (ruling R27), instead of the empty list external-mode
  extraction produced.
* **Rejection** — a parameter type outside the SMT-visible surface, and a quantified `require`.

`ProbeAssert` at the end of the file backs ruling R28: a body `assert` is an enabledness conjunct.

Where a guard's docstring exceeds the project's 100-column limit it is left long on purpose:
`#guard_msgs` compares it against the compiler's message verbatim, as in
`PantherTest/ProbeNatEnumeration.lean`, so rewrapping would break the guard.
-/

-- Both `Bad` and `BadQ` are written to the D17 convention, whose `generating`/`now_ms` are consumed
-- by the tester runtime and never by an action body.
set_option linter.unusedVariables false

namespace PantherTest.GenTester

/-- A width-stable one-word rendering of an `ArgSort`, so the metadata guards below cannot break on
`Repr`'s line wrapping. -/
def showSort : ArgSort → String
  | .bool => "bool"
  | .bv w => s!"bv{w}"
  | .enum c => s!"enum{c}"

/-- One line naming everything `#gen_tester` decided the sampler must pin, and under which SMT
symbols: the free parameters, the pre-state fields, and the two convention symbols. -/
def summarize (t : ActionTemplate) : String :=
  let params := t.paramSyms.toList.map fun p => s!"{p.name}:{showSort p.sort}"
  let state := t.stateSyms.toList.map fun (sym, field, sort) => s!"{sym}->{field}:{showSort sort}"
  s!"action {t.action}; params [{String.intercalate ", " params}]; " ++
    s!"state [{String.intercalate ", " state}]; gen {t.generatingSym}; now {t.nowSym}"

/-- Draw `count` values for a single free `BitVec` parameter from one session over `template`,
threading the PRNG exactly as `PantherTest/Sampler.lean`'s `runSamples` does. -/
def drawValues (template : String) (params : Array ArgSpec) (seed count : Nat) : IO (List Nat) := do
  let tm ← cvc5.Env.runIO cvc5.TermManager.new
  let s ← Session.create tm template seed
  let mut gen := mkStdGen seed
  let mut out : List Nat := []
  for _ in [0:count] do
    let (r, g) ← Sampler.sample s params gen
    gen := g
    match r with
    | some { values := #[.bv _ n], .. } => out := n :: out
    | _ => throw <| IO.userError "expected a sample"
  return out.reverse

/-- The eleven values `Toy.step`'s `require v > 3 ∧ v ≠ 7` leaves legal, written out rather than
derived, so the M2 assertion names the set it gates on. -/
def legalValues : List Nat := [4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15]

-- Ties the literal set above to the predicate `PantherTest/Sampler.lean` already samples against,
-- so the two tests cannot drift apart.
#guard legalValues == (List.range 16).filter allowed

/-- A stable one-line rendering of one outcome of `Toy.nctModule.exec`: the constructor, the
assertion id, and only the procedure-name segment of `assertionInfo`. The `line:column` tail of that
string moves whenever `PantherTest/Toy.lean`'s preamble does, and is not what this test pins. -/
def renderOutcome : Veil.ExecutionOutcome Int (Toy.State Toy.FieldConcreteType) → String
  | .success st => s!"success x={st.x}"
  | .assertionFailure e st =>
    let site := ((Toy.nctModule.assertionInfo e).getD "?").splitOn ":" |>.headD "?"
    s!"assertionFailure id={e} at={site} x={st.x}"
  | .divergence => "divergence"

/-- Replays one label from the type-default pre-state, as the T3.1 oracle will. -/
def replay (l : Toy.Label) : List String :=
  (Toy.nctModule.exec l default ⟨false⟩).map renderOutcome

end PantherTest.GenTester

open PantherTest.GenTester

/-!
### Snapshot
-/

/--
info: (set-logic ALL)
(declare-const st.x Bool)
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
(declare-const v (_ BitVec 4))
(assert (not (not (and (bvugt v #b0011) (and (not (= v #b0111)) (not false))))))
-/
#guard_msgs in
#eval IO.println Toy.step.template.smt

/-- info: action step; params [v:bv4]; state [st.x->x:bool]; gen generating; now now_ms -/
#guard_msgs in
#eval IO.println (summarize Toy.step.template)

/--
info: (set-logic ALL)
(declare-const st.x Bool)
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
-/
#guard_msgs in
#eval IO.println Toy.noop.template.smt

/-- info: action noop; params []; state [st.x->x:bool]; gen generating; now now_ms -/
#guard_msgs in
#eval IO.println (summarize Toy.noop.template)

-- `Toy` declares no `immutable individual`, so its `Theory` record is empty and the theory slot
-- ruling R32 added is vacuous here: nothing to track, nothing for a session to bind once.
/-- info: step #[]; noop #[]; read none -/
#guard_msgs in
#eval IO.println s!"step {repr Toy.step.template.theorySyms}; \
  noop {repr Toy.noop.template.theorySyms}; \
  read {repr (Toy.nctModule.readTheoryField {} "x")}"

/-!
### Equivalence with the hand-written template
-/

/-- info: gen-set true; hand-set true; equal true; all-legal true; deterministic true -/
#guard_msgs in
#eval show IO Unit from do
  let genT := Toy.step.template
  let gen ← drawValues genT.smt genT.paramSyms 42 300
  let hand ← drawValues PantherTest.Toy.stepTemplate #[{ name := "step_v", sort := .bv 4 }] 42 300
  let again ← drawValues genT.smt genT.paramSyms 42 300
  let genSet := distinctSorted gen
  let handSet := distinctSorted hand
  IO.println <| s!"gen-set {genSet == legalValues}; hand-set {handSet == legalValues}; " ++
    s!"equal {genSet == handSet}; all-legal {gen.all allowed}; deterministic {gen == again}"

/-!
### Replay semantics of the emitted `nctModule`
-/

/--
info: violating [assertionFailure id=0 at=step x=false]; legal [success x=true]; noop [success x=false]
-/
#guard_msgs in
#eval IO.println <| s!"violating {replay (.step true 0 2)}; legal {replay (.step true 0 5)}; " ++
  s!"noop {replay (.noop true 0)}"

/-!
### Rejection

Two surfaces the sampler needs, each guarded by `#gen_tester` itself. `Bad` carries a parameter of
a type with no SMT sort; `BadQ` carries a `require` whose quantifier survives the `veil_bmc` prefix.
Both modules pass `#gen_spec` unguarded, which is a measurement in its own right: `Option Bool` is
finite, so the `Veil.Enumeration` / `Veil.FinEncodableInjOnly` deriving handlers that reject `Nat`
(`PantherTest/ProbeNatEnumeration.lean`) accept it, and the rejection is `#gen_tester`'s alone.

`BadQ`'s bound variable is load-bearing on purpose. A quantifier the body does not use — say
`∀ w : BitVec 4, w = w → v > 3` — is discharged by the prefix's simp sets and never reaches the SMT
term, so `#gen_tester` accepts the module and the probe measures nothing.
-/

veil module Bad
individual b : Bool
#gen_state
after_init { b := false }

action f (generating : Bool) (now_ms : BitVec 64) (o : Option Bool) {
  require o = some true
  b := generating
}

invariant [trivial] True
#gen_spec
/-- error: #gen_tester: parameter `o : Option Bool` of `f` is neither `Bool` nor `BitVec k` -/
#guard_msgs in
#gen_tester [f]
end Bad

veil module BadQ
individual z : Bool
#gen_state
after_init { z := false }

action q (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4) {
  require ∀ w : BitVec 4, v + w ≠ 0
  z := generating
}

invariant [trivial] True
#gen_spec
/-- error: #gen_tester: template for `q` contains a quantifier; flatten the spec -/
#guard_msgs in
#gen_tester [q]
end BadQ

/-!
### A body `assert` is an enabledness conjunct (ruling R28)

The enabledness formula is `¬ act.ext.wp ⊤ ⊥`, where `⊥ = fun _ _ _ => False` is the
assertion-failure continuation, so a body `assert` constrains the sample exactly as a `require`
does — visible below as `(not (= v #b0111))` in place of `step`'s trailing `(not false)`, which is
that same continuation when nothing asserts. The sampler therefore never draws a label the spec's
own `assert`s reject. Replay is unaffected: internal-mode extraction still raises each violation
with its own id, and `require` and `assert` get distinct ones.
-/

veil module ProbeAssert
individual w : Bool
#gen_state
after_init { w := false }

action a (generating : Bool) (now_ms : BitVec 64) (v : BitVec 4) {
  require v > 3
  assert v ≠ 7
  w := generating
}

invariant [trivial] True
#gen_spec
#gen_tester [a]
end ProbeAssert

/--
info: (set-logic ALL)
(declare-const st.w Bool)
(declare-const generating Bool)
(declare-const now_ms (_ BitVec 64))
(declare-const v (_ BitVec 4))
(assert (not (not (and (bvugt v #b0011) (not (= v #b0111))))))
-/
#guard_msgs in
#eval IO.println ProbeAssert.a.template.smt

/-- info: v=7 [assertFail id=1 at=a]; v=2 [assertFail id=0 at=a]; v=5 [success] -/
#guard_msgs in
#eval show IO Unit from do
  let render : Veil.ExecutionOutcome Int (ProbeAssert.State ProbeAssert.FieldConcreteType) → String
    | .success _ => "success"
    | .assertionFailure e _ =>
      let site := ((ProbeAssert.nctModule.assertionInfo e).getD "?").splitOn ":" |>.headD "?"
      s!"assertFail id={e} at={site}"
    | .divergence => "divergence"
  let replayA (v : BitVec 4) :=
    (ProbeAssert.nctModule.exec (.a true 0 v) default ⟨false⟩).map render
  IO.println <| s!"v=7 {replayA 7}; v=2 {replayA 2}; v=5 {replayA 5}"
