module
public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880.Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w445085 {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (w227885 : rr ≤ w743383) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.w606607
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.w363519
  have h3 := b.w804391
  have h4 := b.w183412
  linarith

theorem w956034 {C₂ w089285 w586233 r rr o : ℝ} (hC₂ : |C₂| ≤ K) (w004267 : Θ ^ 100 * w089285 ≤ η) (w726358 : w586233 ≤ w089285) (w547613 : 0 ≤ w586233)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (w116903 : 0 ≤ o) (w939206 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * w586233 + C₂ * η * Real.sqrt (r * w743383) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.w178812
  have w796717 := b.w625377
  have w101576 := b.w183412
  have hη := b.w890138
  have hT := b.v407331
  have t1 : C₂ * w586233 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK w547613).trans (b.w172089 w004267 w726358 w547613)
  have w896916 : Real.sqrt (r * w743383) ≤ w743383 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ w743383 := hr.trans b.w804391
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * w743383) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * w743383) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * w743383) ≤ K * η * Real.sqrt (r * w743383) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * w743383 := mul_le_mul_of_nonneg_left w896916 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.w900754
  have w337249 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have w886000 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have w823203 : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) w116903
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left w939206 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.w263107 hx
  have w748634 : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.w545131 (by linarith)
      _ ≤ Real.sqrt η / 100 := b.w263107 hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end w920300.v468098.w167928.w777880.Base
