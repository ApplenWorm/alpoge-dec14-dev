import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w403630 : w594315 := by
  intro hG hE L Ω F _ _ _ _ _ b hb z ι _ v i _ hl
  have g := hG L Ω F b hb (v i) z ((hl _).2 ⟨i, rfl⟩)
  exact hE L Ω F b hb Ω⟮z⟯ ι v _ g.1 fun w => (g.2.1 w).symm.trans (hl w)

end w439130.w902588.w984841
