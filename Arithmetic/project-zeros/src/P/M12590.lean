module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w392250 {sc : w816080} (hT : w648824.w841544 sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * w883580.w001460 (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * w648824.v670591 sc 8 := by
  set T := sc.T with w954161
  have w879478 : (100 : ℝ) ≤ T := sc.w487912
  have w404670 : 0 < T := by linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w646646 : 0 ≤ M := by linarith
  have w463283 : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w551961 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg w646646 (Real.rpow_nonneg w404670.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right w463283 (Real.rpow_nonneg w404670.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
  have w341115 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul w404670.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w673009 : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg w404670.le _) (Real.rpow_nonneg w404670.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul w404670.le]; norm_num
  have hk : w883580.w001460 (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold w883580.w001460
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) w404670 ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) w404670.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg w404670.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w032394 : w648824.v670591 sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [w032394]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end w920300.v468098.w211720
