import Mathlib

open MeasureTheory
open scoped ENNReal

namespace w439130.w772194.w438592.w972669.w663391

theorem w106918 {α : Type*} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    {L : α → ℝ} (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hfin : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≠ ⊤) :
    ENNReal.ofReal (Real.exp (∫⁻ x, ENNReal.ofReal (L x) ∂μ).toReal) ≤
      1 + ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ := by
  set I := ∫⁻ x, ENNReal.ofReal (L x) ∂μ with hI
  set t := I.toReal with ht
  have w846707 : 0 ≤ t := ENNReal.toReal_nonneg
  have w354342 : 0 < Real.exp t := Real.exp_pos t
  have w167635 : ∀ x, ENNReal.ofReal (Real.exp t - 1) + ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (L x) ≤
      ENNReal.ofReal (Real.exp (L x) - 1) + ENNReal.ofReal (Real.exp t * t) := by
    intro x
    have h1 : Real.exp t * (L x - t + 1) ≤ Real.exp (L x) := by
      have := Real.add_one_le_exp (L x - t)
      calc Real.exp t * (L x - t + 1) ≤ Real.exp t * Real.exp (L x - t) := by gcongr
        _ = Real.exp (L x) := by rw [← Real.exp_add]; ring_nf
    have e1 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp w846707)
    have e2 : 0 ≤ Real.exp (L x) - 1 := sub_nonneg.mpr (Real.one_le_exp (h0 x))
    rw [← ENNReal.ofReal_mul w354342.le, ← ENNReal.ofReal_add e1 (mul_nonneg w354342.le (h0 x)),
      ← ENNReal.ofReal_add e2 (mul_nonneg w354342.le w846707)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [h1]
  have hint := lintegral_mono (μ := μ) w167635
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul _ (hL.ennreal_ofReal), lintegral_add_right _ measurable_const,
    lintegral_const] at hint
  set X := ∫⁻ x, ENNReal.ofReal (Real.exp (L x) - 1) ∂μ with hX
  by_cases w394185 : X = ⊤
  · simp [w394185]
  have w900614 : μ Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hμ
  have w670618 : (μ Set.univ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  have w688553 := ENNReal.toReal_mono (by finiteness) hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal w354342.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_exp w846707)),
    ENNReal.toReal_ofReal (mul_nonneg w354342.le w846707)] at w688553
  have w036682 : Real.exp t * (1 - t) ≤ 1 := by
    have := Real.add_one_le_exp (-t)
    calc Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [← ENNReal.ofReal_toReal w394185, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← ht] at w688553
  nlinarith [mul_nonneg (sub_nonneg.mpr w670618) (by nlinarith [w036682] : (0:ℝ) ≤ Real.exp t * t - (Real.exp t - 1))]

end w439130.w772194.w438592.w972669.w663391
