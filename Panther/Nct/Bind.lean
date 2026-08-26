import Panther.Nct.Smt.Session

/-!
# Binding a module's theory and state into a sampling session

The two assertions that turn an `ActionTemplate`'s enabledness formula into a question about one
concrete run: the theory, pinned once per session (ruling R32), and the pre-state plus the two
convention symbols, pinned per sample. Both read their values back through the `NctModule`'s own
accessors, so a binding exercises the metadata `#gen_tester` emitted rather than a hand-copied
table.
-/

namespace Panther.Nct.Bind

/-- Pins every theory symbol of `t` to its value under `th` at the solver's base scope — once per
session, the theory being constant for a run (ruling R32).

Args:
  s: an open session over `t.smt`.
  t: the template whose theory symbols are to be pinned.
  M: the module the template came from, consulted for the field values.
  th: the theory instance to pin them to.

Raises:
  `IO.userError` if a template symbol is absent from the session, or if `readTheoryField` does not
  know a field the template names.
-/
def bindTheory (s : Smt.Session) (t : ActionTemplate) (M : NctModule ρ σ κ) (th : ρ) : IO Unit := do
  for (sym, field, _) in t.theorySyms do
    let some v := M.readTheoryField th field
      | throw <| IO.userError s!"readTheoryField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))

/-- Pins every pre-state symbol of `t` to its value in `st` (ruling R24: all fields), plus
`generating` and `now_ms`. The caller scopes it with `push`/`pop` around the sample.

Args:
  s: an open session over `t.smt`.
  t: the template whose symbols are to be pinned.
  M: the module the template came from, consulted for the field values.
  st: the pre-state to pin them to.
  generating: the value for the template's `generating` symbol.
  nowMs: the value for the template's `now_ms` symbol.

Raises:
  `IO.userError` if a template symbol is absent from the session, or if `readField` does not know a
  field the template names.
-/
def bindState (s : Smt.Session) (t : ActionTemplate) (M : NctModule ρ σ κ) (st : σ)
    (generating : Bool) (nowMs : Nat) : IO Unit := do
  for (sym, field, _) in t.stateSyms do
    let some v := M.readField st field
      | throw <| IO.userError s!"readField does not know the field `{field}`"
    s.assert (← s.mkEq (← s.sym! sym) (← s.mkValue v))
  s.assert (← s.mkEq (← s.sym! t.generatingSym) (← s.mkValue (.bool generating)))
  s.assert (← s.mkEq (← s.sym! t.nowSym) (← s.mkValue (.bv 64 nowMs)))

end Panther.Nct.Bind
