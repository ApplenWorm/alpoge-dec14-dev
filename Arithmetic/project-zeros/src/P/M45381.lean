module
public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880.Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w450001 {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (w653026 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (w116903 : 0 ≤ o) (w122121 : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.w487912
  have w404670 := b.v407331
  have w944431 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w715732 : 100 * T ≤ h := by linarith [b.w712866, mul_le_mul_of_nonneg_right hT w404670.le]
  have w244889 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left w653026 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have w594022 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.w076532
  have w600418 : 2 * K ^ 2 ≤ Θ := by linarith [b.w587033, b.w133489, b.w183412, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have w846707 := Real.sqrt_nonneg (rr + 1)
  have w342257 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.w178812]
  have w216465 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [w342257] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.w183412]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right w600418 (by linarith)
    nlinarith
  have w797009 : 0 ≤ T⁻¹ := inv_nonneg.mpr w404670.le
  have w966046 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have w833117 : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt w404670), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) w797009]
  have w419565 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right w216465 w116903
  have w040200 : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left w833117 hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have w488252 : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.w052124 (by positivity)
  have w212805 : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have w306891 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w574061 : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have w727708 : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.w052124]

theorem w703772 {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (w653026 : 1 ≤ ρ) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383)
    (w116903 : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.w487912
  have w404670 := b.v407331
  have w944431 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w715732 : 100 * T ≤ h := by linarith [b.w712866, mul_le_mul_of_nonneg_right hT w404670.le]
  have w244889 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left w653026 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have w594022 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.w076532
  have w600418 : 2 * K ^ 2 ≤ Θ := by linarith [b.w587033, b.w133489, b.w183412, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have w846707 := Real.sqrt_nonneg (rr + 1)
  have w342257 := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.w178812]
  have w216465 : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [w342257] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.w183412]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right w600418 (by linarith)
    nlinarith
  have w797009 : 0 ≤ T⁻¹ := inv_nonneg.mpr w404670.le
  have w966046 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have w419565 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right w216465 w116903
  have w930635 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans w594022.le) hK0
  have hs : Θ ≤ s := by simpa using b.w803538 (k := 1) (by norm_num)
  have w344415 : s ≤ s ^ 10000 := b.w106891 (by norm_num)
  have w874173 : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.w181625]; norm_num
  have w853161 : 2 * K ≤ Θ := by nlinarith [b.w587033, b.w133489, b.w183412, b.w178812]
  have w255030 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) w797009
  have w462571 : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have w766643 : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have w845720 : 0 ≤ K * T⁻¹ := mul_nonneg hK0 w797009
  rw [w462571]
  linarith

theorem w964956 {a ρ : ℝ} (ha : a = 7 / 5 * h) (w653026 : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.w487912
  have w404670 := b.v407331
  have w944431 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w715732 : 100 * T ≤ h := by linarith [b.w712866, mul_le_mul_of_nonneg_right hT w404670.le]
  have w244889 : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left w653026 (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have w594022 : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end w920300.v468098.w167928.w777880.Base
