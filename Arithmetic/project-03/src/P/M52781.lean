import P.M57282
import P.M82723

namespace v790910.w248003

open NumberField w217432 IsDedekindDomain WithZero
variable {K : w870640} [NumberField K] {w : w793557 K}

theorem w902272 (E : v200799 w) : w711555.v113605 (E.e.comp (algebraMap K w340002)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem v570682 (E : v200799 w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := w711555.w480797 (E.e.comp (algebraMap K w340002)) (z := a)
  rwa [w902272] at this

theorem v356439 (E : v200799 w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := v570682 E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end v790910.w248003
