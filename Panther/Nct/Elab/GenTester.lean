import Lean
import Veil
import Smt
import Panther.Nct.Types

/-!
# `#gen_tester`

`#gen_tester [act₁, …]`, inside a finalized Veil module `M`, defines
`M.<act>.template : Panther.Nct.ActionTemplate` for every listed action and
`M.nctModule : Panther.Nct.NctModule M.Theory (M.State M.FieldConcreteType) M.Label`.

A template is the SMT-LIB text Veil itself would hand to cvc5 to find parameters enabling the
action. The goal `∀ th st params, ¬ (¬ act.ext.wp ⊤ ⊥ th st)` — `sat trace`'s shape, the formula
to sample under one negation — goes through the `veil_bmc` tactic prefix (everything before
`veil_smt`), and the result through lean-smt's preprocessing and query builder with the context's
propositions as hints, exactly the steps `veil_smt` performs before it calls the solver. The query
lean-smt builds asserts the hints and the negated goal, i.e. the enabledness formula. lean-smt only
declares symbols the formula mentions, so the symbols the sampler must pin (pre-state fields,
theory immutables, `generating`, `now_ms`, parameters) are declared explicitly when the formula
leaves them out. Theory immutables are constant for a whole run, so a session binds them once at
startup, where the state is re-bound per sample (ruling R32).
-/

open Lean Elab Command Term Meta

namespace Panther.Nct.Elab

/-- `#gen_tester [act₁, act₂, …]`, inside a finalized Veil module, emits one
`Panther.Nct.ActionTemplate` per listed action and the module's `Panther.Nct.NctModule` instance. -/
syntax (name := genTester) "#gen_tester" "[" ident,* "]" : command

/-- The SMT-visible sort of a Lean type, if it has one: `Bool` or `BitVec k` for a closed `k`. -/
def sortOf? (ty : Expr) : MetaM (Option ArgSort) := do
  match (← whnf ty).getAppFnArgs with
  | (``Bool, #[]) => return some .bool
  | (``BitVec, #[w]) => return (← (evalNat (← whnf w)).run).map .bv
  | _ => return none

/-- The SMT-LIB sort of an `ArgSort`, spelled as lean-smt's own type translators spell it. -/
def sortTerm : ArgSort → MetaM Smt.Term
  | .bool => return .symbolT "Bool"
  | .bv w => return .mkApp2 (.symbolT "_") (.symbolT "BitVec") (.literalT (toString w))
  | .enum _ => throwError "Veil enums are outside the SMT-visible surface of the spike"

/-- Quotation of an `ArgSort` for the emitted definitions. -/
def quoteSort : ArgSort → CommandElabM Term
  | .bool => `(Panther.Nct.ArgSort.bool)
  | .bv w => `(Panther.Nct.ArgSort.bv $(quote w))
  | .enum c => `(Panther.Nct.ArgSort.enum $(quote c))

/-- An SMT-visible local of the simplified goal: its SMT symbol, Lean user name and sort. -/
structure SymbolInfo where
  smt : String
  userName : Name
  sort : ArgSort

/-- Checks D17 (`generating : Bool` and `now_ms : BitVec 64` come first) and R18 (every parameter
is `Bool` or `BitVec k`), returning the parameters' sorts in declaration order. -/
def parameterSorts (act : Veil.ProcedureSpecification) : TermElabM (Array (Name × ArgSort)) := do
  let sorts ← act.params.mapM fun p => do
    let ty ← elabType p.type
    synthesizeSyntheticMVarsNoPostponing
    let some sort ← sortOf? (← instantiateMVars ty)
      | throwError "#gen_tester: parameter `{p.name} : {p.type}` of `{act.name}` is neither \
          `Bool` nor `BitVec k`"
    return (p.name, sort)
  unless sorts[0]? == some (`generating, .bool) && sorts[1]? == some (`now_ms, .bv 64) do
    throwError "#gen_tester: {act.name} must start with (generating : Bool) (now_ms : BitVec 64)"
  return sorts

/-- The `act.ext.wp` definition Veil generated for an action. -/
def wpIdent (act : Veil.ProcedureSpecification) : Ident :=
  mkIdent (Veil.toWpName (Veil.toExtName act.name))

open Lean.Parser.Term in
/-- `∀ th st params, ¬ (¬ act.ext.wp ⊤ ⊥ th st)`: the enabledness `¬ act.ext.wp ⊤ ⊥ th st` under
one more negation, as `sat trace` states the formula it wants a model of. The goal ranges over the
abstract field representation that Veil's own SMT goals range over; the executable extractions
`exec` runs use the concrete one. -/
def mkEnablednessStx (mod : Veil.Module) (act : Veil.ProcedureSpecification) : TermElabM Term := do
  let params ← act.params.mapM fun p => `(bracketedBinder| ($(mkIdent p.name) : $(p.type)))
  let args := act.params.map (mkIdent ·.name)
  let th := mkIdent `th
  let st := mkIdent `st
  let theoryT ← mod.theoryStx
  let fieldT ← `($(Veil.fieldAbstractDispatcher) $(← mod.uninterpretedParamIdents)*)
  let stateT ← `($(Veil.stateIdent) $fieldT)
  `(∀ ($th : $theoryT) ($st : $stateT) $[$params]*,
      ¬ ¬ $(wpIdent act) $theoryT $stateT $fieldT $args*
        (fun _ => True) (fun _ _ _ => False) $th $st)

/-- `veil_bmc`'s tactic sequence up to, and excluding, `veil_smt`, with three differences: the
action's `ext.wp` definition joins the first simp set (`nextSimp` unfolds the transition relations
of a trace goal, not a bare `wp`, which only happened to unfold when a `require` made it an
implication); the private nonempty-inference step is omitted (it only matters for uninterpreted
sorts, which are out of scope); and `veil_destruct` is restricted to the theory and state records
so that `BitVec` parameters stay bitvectors instead of being split into `Fin`/`Nat` components. -/
def prefixTactic (act : Veil.ProcedureSpecification) (theoryName stateName : Name)
    : TermElabM (TSyntax `tactic) := do
  let dsimpLemmas := #[mkIdent ``Inhabited.default, Veil.fieldAbstractDispatcher,
    Veil.fieldLabelToDomain Veil.stateName, Veil.fieldLabelToCodomain Veil.stateName]
  let dsimpTac ← `(tactic| try dsimp [$[$dsimpLemmas:ident],*])
  let records := #[mkIdent theoryName, mkIdent stateName]
  `(tactic| (veil_simp only [$(mkIdent `nextSimp):ident, $(wpIdent act):ident];
             veil_simp only [↓ $(mkIdent ``Veil.existsQuantifierSimpGuarded):ident];
             veil_intros;
             veil_destruct only [$[$records:ident],*];
             $dsimpTac:tactic;
             veil_simp only [$(mkIdent `smtSimp):ident];
             $dsimpTac:tactic))

/-- Runs the `veil_bmc` prefix on the enabledness goal of `act`, then — as `veil_smt` would —
lean-smt's preprocessing with the context's propositions as hints, and its query builder. Returns
lean-smt's commands and every SMT-visible local of the final context. Rejects a module whose state
or theory holds anything the sampler cannot pin: every field of the `State` and `Theory` records
must be scalar (AR-7). -/
def templateFor (mod : Veil.Module) (act : Veil.ProcedureSpecification)
    : TermElabM (List Smt.Translate.Command × Array SymbolInfo) := do
  let goalType ← elabTerm (← mkEnablednessStx mod act) (some (mkSort levelZero))
  synthesizeSyntheticMVarsNoPostponing
  let goal ← mkFreshExprMVar (← instantiateMVars goalType)
  let theoryName ← resolveGlobalConstNoOverload Veil.theoryIdent
  let stateName ← resolveGlobalConstNoOverload Veil.stateIdent
  let tac ← prefixTactic act theoryName stateName
  let goals ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  let [g] := goals
    | if goals.isEmpty then
        throwError "#gen_tester: `{act.name}` is never enabled; its enabledness simplified to False"
      else
        throwError "#gen_tester: expected one goal after simplifying `{act.name}`, got \
          {goals.length}"
  g.withContext do
    let hs := (← Smt.Preprocess.getPropHyps).map Expr.fvar
    let mut visible : Array (FVarId × Name × ArgSort) := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if let some sort ← sortOf? d.type then
        visible := visible.push (d.fvarId, d.userName, sort)
    -- The `State` record's fields are exactly the module's mutable components
    -- (`Veil/Frontend/DSL/Module/Util/StateTheory.lean:197`); the immutable ones land in `Theory`.
    for sc in mod.mutableComponents do
      let some d := (← getLCtx).findFromUserName? (Name.append `st sc.name)
        | throwError "#gen_tester: state field `{sc.name}` vanished while simplifying `{act.name}`"
      unless (← sortOf? d.type).isSome do
        throwError "#gen_tester: state field `{sc.name} : {d.type}` is neither `Bool` nor \
          `BitVec k`; the SMT-visible state must be scalar (AR-7)"
    -- The `Theory` record's fields are the module's immutable components; the runtime binds them
    -- once per session, so they must be pinnable on the same terms as the state (ruling R32).
    for sc in mod.immutableComponents do
      let some d := (← getLCtx).findFromUserName? (Name.append `th sc.name)
        | throwError "#gen_tester: theory field `{sc.name}` vanished while simplifying \
          `{act.name}`"
      unless (← sortOf? d.type).isSome do
        throwError "#gen_tester: theory field `{sc.name} : {d.type}` is neither `Bool` nor \
          `BitVec k`; the SMT-visible theory must be scalar (AR-7)"
    -- `veil_smt` under `veil.smt.trust true` runs lean-smt with `embedBool := false`.
    let steps := #[Smt.Preprocess.pushHintsToCtx, Smt.Preprocess.intros,
      Smt.Preprocess.negateGoal, Smt.Preprocess.normalize,
      Smt.Preprocess.embeddingWithConfig { embedBool := false }]
    let ⟨map, hs, mv⟩ ← Smt.Preprocess.applySteps g hs steps
    mv.withContext do
      -- lean-smt's normalizer re-binds the `Bool` locals the formula mentions as `Prop`s under
      -- fresh names. `Result.map` leads from each new local back to the old one, so the original
      -- names are restored before the query is built and the symbols keep their Lean names.
      let newOf (fv : FVarId) : FVarId :=
        map.fold (init := fv) fun acc new olds =>
          if new.isFVar && olds.contains (.fvar fv) then new.fvarId! else acc
      let mut lctx ← getLCtx
      let mut finals : Array (FVarId × Name × ArgSort) := #[]
      for (fv, name, sort) in visible do
        let fv' := newOf fv
        unless lctx.contains fv' do
          throwError "#gen_tester: `{name}` vanished while simplifying `{act.name}`"
        lctx := lctx.setUserName fv' name
        finals := finals.push (fv', name, sort)
      withLCtx lctx (← getLocalInstances) do
        let (fvNames, _) ← Smt.genUniqueFVarNames
        let cmds ← Smt.prepareSmtQuery hs.toList fvNames
        let syms := finals.map fun (fv', name, sort) =>
          { smt := fvNames.getD fv' name.toString, userName := name, sort : SymbolInfo }
        return (cmds, syms)

/-- Whether an SMT term contains a quantifier. -/
partial def hasQuantifier : Smt.Term → Bool
  | .forallT .. | .existsT .. => true
  | .arrowT a b | .appT a b => hasQuantifier a || hasQuantifier b
  | .letT _ a b => hasQuantifier a || hasQuantifier b
  | .literalT _ | .symbolT _ => false

/-- Rejects a lean-smt command the sampler cannot work with: uninterpreted sorts (lean-smt's
fallback for untranslatable types), function symbols, quantifiers, and declared symbols that are
none of a pre-state field, a theory immutable or a parameter (the sampler could not pin them). -/
def checkCommand (act : Name) (tracked : Array String) : Smt.Translate.Command → CommandElabM Unit
  | .declareSort nm _ | .defineSort nm _ _ =>
    throwError "#gen_tester: template for `{act}` declares the uninterpreted sort `{nm}`"
  | .declare nm (.arrowT ..) =>
    throwError "#gen_tester: template for `{act}` declares the function symbol `{nm}`"
  | .declare nm _ => do
    unless tracked.contains nm do
      throwError "#gen_tester: template for `{act}` declares `{nm}`, which is neither a state \
        field, a theory immutable, nor a parameter of the action"
  | .assert tm => do
    if hasQuantifier tm then
      throwError "#gen_tester: template for `{act}` contains a quantifier; flatten the spec"
  | .defineFun nm _ _ tm _ => do
    if hasQuantifier tm then
      throwError "#gen_tester: template for `{act}` contains a quantifier in `{nm}`"
  | .setLogic _ => pure ()
  | cmd => throwError "#gen_tester: unexpected command in the template for `{act}`: {toString cmd}"

/-- `matchAltExpr` quotations as the `matchAlt` nodes a `match … with` splice expects. -/
def matchAlts (alts : Array (TSyntax ``Lean.Parser.Term.matchAltExpr))
    : Array (TSyntax ``Lean.Parser.Term.matchAlt) :=
  alts.map (⟨·.raw⟩)

/-- One action's emitted `ActionTemplate`, plus what `nctModule` needs to know about it. -/
structure Emitted where
  /-- The action the template was emitted for. -/
  act : Veil.ProcedureSpecification
  /-- Parameters after `generating`/`now_ms`, with their sorts. -/
  freeParams : Array (Name × ArgSort)

/-- Extracts every action of the module in *internal* mode, as `M.<act>.extracted`, skipping the
ones already in the environment.

Veil extracts actions only through `act.ext`, where a `require` is an assumption on the caller: a
violated one prunes the execution, so `exec` would return `[]` and name no assertion. Internal mode
extracts `require` as `VeilExecM.assert` (`ConstrainedExtractResult.require_VeilM`,
`Veil/Frontend/DSL/Action/Extract.lean:339-344`), so a violation becomes
`Veil.ExecutionOutcome.assertionFailure exId st` (`getExecutionOutcome`, `:377-381`) — the outcome
the oracle reads, with `exId` resolved through `nctModule.assertionInfo`. Veil declines to extract
the actions in this mode upstream because doing so doubles extraction time (the note above
`specializeAndExtractInternalMode`, `:249`); the tester pays it, and pays it for *every* action,
because the runtime replays labels of actions no template was asked for.

`injectedBinders` is empty: those binders only assume instances for the module's sorts, and
`#gen_tester` refuses modules that have any. The remaining arguments mirror the `#extract!`
`Veil.Extract.runGenExtractCommand` emits, except that `intoMonadicActions` is `true`, so each
extraction is a `VeilMultiExecM` value `Veil.Extract.extractAllOutcomes` can run. -/
def extractInternalMode (mod : Veil.Module) : CommandElabM Unit := do
  for act in mod.actions do
    unless (← getEnv).contains (mod.name ++ Veil.toExtractedName act.name) do
      Veil.Extract.specializeAndExtractSingle (injectedBinders := #[])
        (extraDsimpsForSpecialize := #[]) (κ := mkIdent ``Std.Format)
        (useWeak := false) (intoMonadicActions := true) mod act.info

/-- The name Veil gives the extracted initializer: `M.initializer.ext.extracted`
(`Veil/Frontend/DSL/Action/Extract.lean:247`, `specializeAndExtractInitializer`). -/
def extractedInitializerName : Name :=
  Veil.toExtractedName (Veil.toExtName Veil.initializerName)

/-- Extracts `after_init` through Veil's own initializer extraction, skipping it if already
present. `specializeAndExtractInitializer` fixes the external mode and `intoMonadicActions := true`,
so the result is a `VeilMultiExecM` that `Veil.Extract.extractValidStates` runs. External is right
here where the actions need internal (ruling R27): `after_init` carries no `require`, so the mode
distinction has nothing to bite on. `#gen_spec` alone leaves no extracted initializer behind, so
without this the runtime would have to read the initial state off the type default, which zeroes
every field. -/
def extractInitializer (mod : Veil.Module) : CommandElabM Unit := do
  unless (← getEnv).contains (mod.name ++ extractedInitializerName) do
    Veil.Extract.specializeAndExtractInitializer (injectedBinders := #[])
      (extraDsimpsForSpecialize := #[]) (κ := mkIdent ``Std.Format) (useWeak := false) mod

open Lean.Parser.Term in
/-- Elaborates `#gen_tester [act₁, …]`: builds one SMT template per listed action, extracts every
action of the module in internal mode and the initializer in external mode, and emits
`M.<act>.template` and `M.nctModule`. -/
@[command_elab genTester]
def elabGenTester : CommandElab := fun stx => do
  let `(#gen_tester [$actIds:ident,*]) := stx | throwUnsupportedSyntax
  let mod ← Veil.getCurrentModule
    (errMsg := m!"#gen_tester must be used inside a Veil module, after #gen_spec")
  mod.throwIfSpecNotFinalized
  unless (← mod.uninterpretedParamIdents).isEmpty do
    throwError "#gen_tester: modules with uninterpreted sorts or parameters are not supported"
  let listed ← actIds.getElems.mapM fun id => do
    let some act := mod.actions.find? (·.name == id.getId)
      | throwErrorAt id "#gen_tester: `{id.getId}` is not an action of `{mod.name}`; actions: \
          {mod.actions.map (·.name)}"
    return act
  if listed.isEmpty then throwError "#gen_tester: no actions listed"
  for id in actIds.getElems, i in [0:actIds.getElems.size] do
    if (actIds.getElems.extract 0 i).any (·.getId == id.getId) then
      throwErrorAt id "#gen_tester: `{id.getId}` is listed twice"
  extractInternalMode mod
  extractInitializer mod
  let mut emitted : Array Emitted := #[]
  let mut stateFields : Array (Veil.StateComponent × SymbolInfo) := #[]
  let mut theoryFields : Array (Veil.StateComponent × SymbolInfo) := #[]
  for act in listed do
    let (sorts, cmds, syms) ← liftTermElabM do
      let sorts ← parameterSorts act
      let (cmds, syms) ← templateFor mod act
      return (sorts, cmds, syms)
    let find (n : Name) := syms.find? (·.userName == n)
    let some generating := find `generating
      | throwError "#gen_tester: `generating` vanished while simplifying `{act.name}`"
    let some now := find `now_ms
      | throwError "#gen_tester: `now_ms` vanished while simplifying `{act.name}`"
    let freeParams := sorts[2:].toArray
    let params ← freeParams.mapM fun (n, _) => match find n with
      | some s => pure s
      | none => throwError "#gen_tester: parameter `{n}` vanished while simplifying `{act.name}`"
    let fields := mod.signature.filterMap fun sc => (find (Name.append `st sc.name)).map (sc, ·)
    let thFields := mod.immutableComponents.filterMap fun sc =>
      (find (Name.append `th sc.name)).map (sc, ·)
    -- Every action destructs the same `st` and `th`, so the first action's fields serve
    -- `nctModule`.
    if emitted.isEmpty then
      stateFields := fields
      theoryFields := thFields
    let tracked := fields.map (·.2) ++ thFields.map (·.2) ++ #[generating, now] ++ params
    let declared := cmds.filterMap fun | .declare nm _ => some nm | _ => none
    let missing := tracked.filter (fun s => !declared.contains s.smt)
    let extra ← liftTermElabM <| missing.toList.mapM fun s =>
      return Smt.Translate.Command.declare s.smt (← sortTerm s.sort)
    let cmds := Smt.Translate.Command.setLogic "ALL" :: extra ++ cmds
    cmds.forM (checkCommand act.name (tracked.map (·.smt)))
    let smt := Smt.Translate.Command.cmdsAsQuery cmds
    let stateStx ← fields.mapM fun (sc, s) => do
      `(($(quote s.smt), $(quote sc.name.toString), $(← quoteSort s.sort)))
    let theoryStx ← thFields.mapM fun (sc, s) => do
      `(($(quote s.smt), $(quote sc.name.toString), $(← quoteSort s.sort)))
    let paramStx ← params.mapM fun s => do
      `({ name := $(quote s.smt), sort := $(← quoteSort s.sort) : Panther.Nct.ArgSpec })
    elabCommand (← `(def $(mkIdent (act.name ++ `template)) : Panther.Nct.ActionTemplate := {
        $(mkIdent `action):ident := $(quote act.name.toString)
        smt := $(quote smt)
        stateSyms := #[$stateStx,*]
        theorySyms := #[$theoryStx,*]
        paramSyms := #[$paramStx,*]
        generatingSym := $(quote generating.smt)
        nowSym := $(quote now.smt) }))
    emitted := emitted.push { act, freeParams }
  let theoryT ← mod.theoryStx
  let stateT ← `($(Veil.stateIdent) $(Veil.fieldConcreteDispatcher))
  let templates := emitted.map fun e => mkIdent (e.act.name ++ `template)
  let execAlts ← mod.actions.mapM fun act => do
    let binders := act.params.map (mkIdent ·.name)
    let extracted := mkIdent (Veil.toExtractedName act.name)
    `(matchAltExpr| | $(mkIdent (Veil.labelTypeName ++ act.name)) $binders* =>
        Veil.Extract.extractAllOutcomes ($extracted $theoryT $stateT $binders*) th st)
  let mut mkLabelAlts ← emitted.mapM fun e => do
    let ctor := mkIdent (Veil.labelTypeName ++ e.act.name)
    let pats ← e.freeParams.mapM fun (n, s) => match s with
      | .bv w => `(Panther.Nct.Value.bv $(quote w) $(mkIdent n))
      | .bool => `(Panther.Nct.Value.bool $(mkIdent n))
      | .enum _ => `(Panther.Nct.Value.enum $(mkIdent n))
    let args ← e.freeParams.mapM fun (n, s) => match s with
      | .bv w => `(BitVec.ofNat $(quote w) $(mkIdent n))
      | _ => `($(mkIdent n))
    `(matchAltExpr| | $(quote e.act.name.toString), #[$pats,*] =>
        some ($ctor generating now_ms $args*))
  mkLabelAlts := mkLabelAlts.push (← `(matchAltExpr| | _, _ => none))
  let labelNameAlts ← mod.actions.mapM fun act =>
    `(matchAltExpr| | $(mkIdent (Veil.labelTypeName ++ act.name)) .. => $(quote act.name.toString))
  let labelArgsAlts ← mod.actions.mapM fun act => do
    let binders := act.params.map (mkIdent ·.name)
    let parts ← act.params.mapM fun p =>
      `($(quote (p.name.toString ++ "=")) ++ reprStr $(mkIdent p.name))
    `(matchAltExpr| | $(mkIdent (Veil.labelTypeName ++ act.name)) $binders* =>
        String.intercalate " " [$parts,*])
  let mut readFieldAlts ← stateFields.mapM fun (sc, s) => do
    let value ← match s.sort with
      | .bv w => `(Panther.Nct.Value.bv $(quote w) (BitVec.toNat (st).$(mkIdent sc.name)))
      | .bool => `(Panther.Nct.Value.bool (st).$(mkIdent sc.name))
      | .enum _ => throwError "#gen_tester: enum-typed state fields are not supported"
    `(matchAltExpr| | $(quote sc.name.toString) => some $value)
  readFieldAlts := readFieldAlts.push (← `(matchAltExpr| | _ => none))
  let mut readTheoryAlts ← theoryFields.mapM fun (sc, s) => do
    let value ← match s.sort with
      | .bv w => `(Panther.Nct.Value.bv $(quote w) (BitVec.toNat (th).$(mkIdent sc.name)))
      | .bool => `(Panther.Nct.Value.bool (th).$(mkIdent sc.name))
      | .enum _ => throwError "#gen_tester: enum-typed theory fields are not supported"
    `(matchAltExpr| | $(quote sc.name.toString) => some $value)
  readTheoryAlts := readTheoryAlts.push (← `(matchAltExpr| | _ => none))
  let sources := Veil.extractAssertionSources (← Veil.globalEnv.get).assertions (← getFileMap)
  let mut assertionAlts ← sources.toList.filter (·.2.moduleName == mod.name)
    |>.toArray.qsort (·.1 < ·.1) |>.mapM fun (id, info) =>
      `(matchAltExpr| | $(quote id.toNat) =>
          some $(quote s!"{info.procedureName}:{info.line}:{info.column}"))
  assertionAlts := assertionAlts.push (← `(matchAltExpr| | _ => none))
  let nctModule := mkIdent `nctModule
  elabCommand (← `(def $nctModule : Panther.Nct.NctModule $theoryT $stateT $(Veil.labelType) := {
      templates := #[$templates,*]
      init := fun th =>
        (Veil.Extract.extractValidStates ($(mkIdent extractedInitializerName) $theoryT $stateT) th
          default).findSome? id
      exec := fun l th st => match l with $(matchAlts execAlts):matchAlt*
      mkLabel := fun name generating now_ms vals =>
        match name, vals with $(matchAlts mkLabelAlts):matchAlt*
      labelName := fun l => match l with $(matchAlts labelNameAlts):matchAlt*
      labelArgs := fun l => match l with $(matchAlts labelArgsAlts):matchAlt*
      readField := fun st f => match f with $(matchAlts readFieldAlts):matchAlt*
      readTheoryField := fun th f => match f with $(matchAlts readTheoryAlts):matchAlt*
      assertionInfo := fun id => match id with $(matchAlts assertionAlts):matchAlt*
      stateJson := Lean.toJson }))

end Panther.Nct.Elab
