import P.M66940

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v383891

private theorem w147710 {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : w375980 m χ h) (hle : h ≤ h') : w375980 m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem w175569 : w046057 := by
  intro w694619 w250473 g n r ε B hg w694869 F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨w803958, χ', w789555, w244452⟩ := w694619 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', w789555, fun m hm => ?_⟩
  refine w147710 (w250473 E g n m (v973109 A E) χ' _ hg hm w803958 (w244452 _ (w694869 F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have w125541 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [w125541]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end w439130.w705092.w494574.v383891
