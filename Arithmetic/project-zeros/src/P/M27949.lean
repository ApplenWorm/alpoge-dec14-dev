module
public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880.Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w692394 {C₄ w089285 w734877 r rr o : ℝ} (w538917 : |C₄| ≤ K) (w004267 : Θ ^ 100 * w089285 ≤ η) (w669172 : w734877 ≤ w089285) (w691608 : 0 ≤ w734877)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (w116903 : 0 ≤ o) (w939206 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * w734877 + C₄ * η * Real.sqrt (r * w743383) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.v407331
  have w857782 : (1 : ℝ) ≤ T := by linarith [b.w487912]
  have hK := b.w178812
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.w076532
  have w796717 := b.w625377
  have w101576 := b.w183412
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans w538917
  have w354839 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have w671926 : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * w734877 ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK w691608).trans (b.w172089 w004267 w669172 w691608)
  have hsr : Real.sqrt (r * w743383) ≤ w743383 := by
    rw [Real.sqrt_le_left (by linarith)]
    have w156941 : r ≤ w743383 := hr.trans b.w804391
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * w743383) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.w890138.le
    have h2 : C₄ * η * Real.sqrt (r * w743383) ≤ K * η * w743383 :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.w890138.le)
    exact h2.trans b.w900754
  have w823203 : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 w939206 w116903 (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have w367731 : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans w367731) hK0
    exact h2.trans (b.w263107 hx)
  have w748634 : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.w545131 (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.w263107 hx)
  have w032053 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have w986238 : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [w032053, w986238]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have w475898 : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have w042049 : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have w055743 : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg w671926 (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have w874698 : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb w055743 (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.w263107 hx
  linarith

end w920300.v468098.w167928.w777880.Base
