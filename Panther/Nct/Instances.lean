import Veil

namespace Panther.Nct

/-- `Veil.FinEncodable` for fixed-width bitvectors, needed because Veil ships the
`Veil.Enumeration (BitVec n)` instance (`Veil/Frontend/Std.lean`) but no `FinEncodable` counterpart,
so a `veil module` action taking a `BitVec n` parameter has no encoding for the derived
`FinEncodableInjOnly` instance on its `Label` type. `BitVec n` is a structure wrapping
`Fin (2 ^ n)`, so both round-trips hold definitionally. -/
instance instFinEncodableBitVec {n : Nat} : Veil.FinEncodable (BitVec n) where
  card := 2 ^ n
  equiv :=
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Panther.Nct
