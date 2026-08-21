import cvc5
import Panther.Nct.Types

open cvc5

namespace Panther.Nct.Smt

/-- Cumulative solver-query accounting for one `Session`. -/
structure SessionStats where
  /-- `checkSatAssuming` calls made. -/
  queries : Nat := 0
  /-- Calls that answered `sat`. -/
  sat : Nat := 0
  /-- Calls that answered `unsat`. -/
  unsat : Nat := 0
  /-- Calls that answered neither, i.e. a timeout or a resource-out. A non-zero count is the
  only way to tell a solver that gave up apart from a genuinely disabled action, since
  `Sampler.sample` returns `none` for both. -/
  unknown : Nat := 0
  /-- Wall-clock milliseconds summed over every call. -/
  totalQueryMs : Nat := 0
  /-- Wall-clock milliseconds of the slowest single call. -/
  maxQueryMs : Nat := 0
deriving Repr, Inhabited

/-- An open cvc5 solver session over a parsed SMT-LIB template, ready for incremental
assumption-driven sampling. -/
structure Session where
  tm : TermManager
  solver : Solver
  sm : SymbolManager
  symbols : Std.HashMap String Term
  /-- Query accounting, updated by every `Session.checkSatAssuming`. -/
  stats : IO.Ref SessionStats

/-- Options every sampling session needs. `seed` is cvc5 1.3.2's global RNG seed and
`sat-random-seed` the seed of MiniSat, the default SAT backend; both are set so a run is
reproducible from the seed alone. -/
def defaultOptions (seed : Nat) : List (String × String) :=
  [("incremental", "true"), ("produce-models", "true"),
   ("produce-unsat-assumptions", "true"),
   ("seed", toString seed), ("sat-random-seed", toString seed)]

/-- Feeds every command in `template` to the solver, failing on the first command whose printed
output is a cvc5 `(error ...)` — a duplicate declaration or malformed assertion, for example —
since `Command.invoke` reports such failures on its output string rather than by throwing. -/
private def parseAll
    (parser : InputParser) (solver : Solver) (sm : SymbolManager) (template : String) :
    IO Unit := do
  -- `isDone` stays false until a null command has actually been read, so terminate on the null
  -- command as `cvc5Test/Unit/ApiInputParser.lean` and lean-smt's `runQuery` both do.
  repeat
    match ← Env.runIO (parser.nextCommand?) with
    | some cmd =>
      let out ← Env.runIO (cmd.invoke solver sm)
      if out.startsWith "(error" then
        throw <| IO.userError s!"template command failed: {out}\ntemplate:\n{template}"
    | none => break

/-- Parses `template` into a fresh cvc5 solver session with reproducible-by-`seed` sampling
options, throwing if any template command fails to elaborate. A non-zero `queryTimeoutMs` caps
each individual `checkSatAssuming` via cvc5's `tlimit-per`; a query that hits the cap answers
`unknown`, which `SessionStats.unknown` counts. -/
def Session.create (tm : TermManager) (template : String) (seed : Nat := 0)
    (queryTimeoutMs : Nat := 0) : IO Session := do
  let (solver, sm, parser) ← Env.runIO do
    let solver ← Solver.new tm
    for (k, v) in defaultOptions seed do
      solver.setOption k v
    if queryTimeoutMs > 0 then
      solver.setOption "tlimit-per" (toString queryTimeoutMs)
    let sm ← SymbolManager.new tm
    let parser ← InputParser.new solver (some sm)
    parser.setIncrementalStringInput (name := "panther-nct")
    parser.appendIncrementalStringInput template
    pure (solver, sm, parser)
  parseAll parser solver sm template
  let symbols ← Env.runIO do
    let mut symbols : Std.HashMap String Term := {}
    for t in (← sm.getDeclaredTerms) do
      symbols := symbols.insert (toString t) t
    pure symbols
  let stats ← IO.mkRef {}
  return { tm, solver, sm, symbols, stats }

/-- Looks up a symbol the template declared, by its printed name. -/
def Session.sym! (s : Session) (name : String) : IO Term :=
  match s.symbols[name]? with
  | some t => pure t
  | none =>
    throw <| IO.userError s!"unknown SMT symbol `{name}`; known: {s.symbols.toList.map (·.1)}"

/-- Opens a new solver assertion scope. -/
def Session.push (s : Session) : IO Unit := Env.runIO (s.solver.push 1)
/-- Closes the most recently opened solver assertion scope. -/
def Session.pop (s : Session) : IO Unit := Env.runIO (s.solver.pop 1)
/-- Asserts a formula unconditionally into the current scope. -/
def Session.assert (s : Session) (t : Term) : IO Unit := Env.runIO (s.solver.assertFormula t)
/-- Checks satisfiability of the current assertions together with the given assumption
literals, timing the call and recording it in the session's `SessionStats`. -/
def Session.checkSatAssuming (s : Session) (as : Array Term) : IO Result := do
  let t0 ← IO.monoMsNow
  let r ← Env.runIO (s.solver.checkSatAssuming as)
  let ms := (← IO.monoMsNow) - t0
  s.stats.modify fun st =>
    { queries := st.queries + 1
      sat := st.sat + (if r.isSat then 1 else 0)
      unsat := st.unsat + (if r.isUnsat then 1 else 0)
      unknown := st.unknown + (if r.isSat || r.isUnsat then 0 else 1)
      totalQueryMs := st.totalQueryMs + ms
      maxQueryMs := max st.maxQueryMs ms }
  return r

/-- Reads the session's cumulative query accounting. -/
def Session.getStats (s : Session) : IO SessionStats := s.stats.get
/-- Returns the subset of the last `checkSatAssuming` call's assumptions that make up the
unsat core. -/
def Session.unsatAssumptions (s : Session) : IO (Array Term) :=
  Env.runIO s.solver.getUnsatAssumptions
/-- Builds the equality term `a = b`. -/
def Session.mkEq (_s : Session) (a b : Term) : IO Term := Env.runIO (a.eqTerm b)
/-- Builds the implication term `a → b`. -/
def Session.mkImp (_s : Session) (a b : Term) : IO Term := Env.runIO (a.impTerm b)
/-- Mints a fresh boolean constant to use as an assumption-literal selector. -/
def Session.mkSelector (s : Session) (name : String) : IO Term := Env.runIO do
  s.tm.mkConst (← s.tm.getBooleanSort) name

/-- Converts a sampled `Value` into the equivalent cvc5 term. -/
def Session.mkValue (s : Session) : Value → IO Term
  | .bv w n => Env.runIO (s.tm.mkBitVector w.toUInt32 n.toUInt64)
  | .bool b => Env.runIO (s.tm.mkBoolean b)
  | .enum _ =>
    throw <| IO.userError
      "enum sorts are not supported by the SMT bridge in this spike; encode enums as BitVec tags"

/-- Parse cvc5's printed value: `#b0101`, `#x1f`, `true`/`false`, `(_ bv5 4)`. -/
def decodePrinted (s : String) : Option Value :=
  if s == "true" then some (.bool true)
  else if s == "false" then some (.bool false)
  else if s.startsWith "#b" then
    let bits := (s.drop 2).copy
    some (.bv bits.length (bits.foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0))
  else if s.startsWith "#x" then
    let hex := (s.drop 2).copy
    some (.bv (hex.length * 4) (hex.foldl (fun acc c =>
      acc * 16 + (c.toNat - (if c.isDigit then '0'.toNat else 'a'.toNat - 10))) 0))
  else if s.startsWith "(_ bv" then
    match (s.drop 5).copy.splitOn " " with
    | [n, w] => (n.toNat?.bind fun n => (w.dropEnd 1).toNat?.map fun w => .bv w n)
    | _ => none
  else none

/-- Decodes a solved term's model value back into a `Value`. -/
def Session.value (s : Session) (t : Term) : IO Value := do
  let v ← Env.runIO (s.solver.getValue t)
  if v.isBitVectorValue then
    match v.getBitVectorValue 2 with
    | .ok bits =>
      pure (.bv bits.length (bits.foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0))
    | .error e => throw <| IO.userError s!"getBitVectorValue: {e}"
  else if v.isBooleanValue then
    match v.getBooleanValue with
    | .ok b => pure (.bool b)
    | .error e => throw <| IO.userError s!"getBooleanValue: {e}"
  else
    match decodePrinted (toString v) with
    | some x => pure x
    | none => throw <| IO.userError s!"cannot decode solver value {toString v}"

end Panther.Nct.Smt
