import P.M49747

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w738162

private theorem w556614 {F : Type} [Field F] [NumberField F] {m : ℕ} {A : Subalgebra F F⸨X⸩} {h h' : ℝ}
    (hh : w630947 m A h) (hle : h ≤ h') : w630947 m A h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem w851797 : w778887 := by
  intro w694619 w092569 g r ε B hg w694869 F E _ _ _ _ _ hr A S hA hS m hm
  obtain ⟨w803958, w244452⟩ := w694619 F E g A
    ((1 + ε) * (w563039 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B) ⟨hA.2.1, hA.2.2⟩
  refine w556614 (w092569 E g m (v973109 A E) _ hg hm w803958 (w244452 (w694869 F hr A S hA hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have w125541 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [w125541]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end w439130.w705092.w738162
