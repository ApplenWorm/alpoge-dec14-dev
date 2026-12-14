module
public import P.M46181

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real Module w351061 Height

theorem w173694 : ∀ (_ : w667333) (_ : w542954), w785598 := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end w439130.w203918
