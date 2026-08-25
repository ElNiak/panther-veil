import Panther.Nct.Oracle

/-!
# Enumerating the enabled set

`enabled` answers "which of these labels may fire here" the slow way: replay every candidate
through the oracle and keep the ones the spec accepts. The sampler answers the same question the
fast way, from the SMT template `#gen_tester` emits. Two independent routes — Veil's extracted
procedure on one side, the translated guard on the other — so their agreement is what
`PantherTest/Enumerate.lean` measures.

Enumeration is exponential in the parameter widths, so it is a test device. The runtime samples.
-/

namespace Panther.Nct.Enumerate

/-- The members of `candidates` the spec of `M` allows to fire from `st` under `th`. -/
def enabled (M : NctModule ρ σ κ) (th : ρ) (st : σ) (candidates : List κ) : List κ :=
  candidates.filter (fun l => Oracle.runLabel M l th st matches .ok _)

end Panther.Nct.Enumerate
