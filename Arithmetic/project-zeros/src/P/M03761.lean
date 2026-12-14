module

public import P.M41277

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w641140 : w248226 := by
  intro G _ _ V _ _ _ ρ
  have w713276 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero w713276
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end w920300
