import P.M99866

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField IsDedekindDomain

namespace w411719

variable {F : Type} [Field F] [NumberField F]

theorem w987650 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem w144960 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (w987650 v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := w987650 v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end w411719

open w411719 in
theorem w255661 : w411719 := by
  intro hS F _ _ q G j x y
  have w107972 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold w708932
  simp only [w107972, w144960]

end w439130.w000119
