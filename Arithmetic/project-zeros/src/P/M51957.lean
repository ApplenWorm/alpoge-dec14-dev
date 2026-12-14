module

public import P.M48366
public import P.M51577

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v173046.w079330

open w883580

theorem w183099 {T : ℝ} (hT : 1 ≤ T) :
    w001460 (T ^ (-3 : ℝ)) (T ^ (1 / 2 : ℝ)) ≤ 2 * T ^ (-(9 / 8) : ℝ) := by
  have w404670 : 0 < T := lt_of_lt_of_le one_pos hT
  have h1 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_mul w404670.le]; norm_num
  have h2 : T ^ (-3 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have h3 : T ^ (-(5 / 2) : ℝ) ≤ T ^ (-(9 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : (2 * T ^ (-(9 / 8) : ℝ)) ^ 2 = 4 * T ^ (-(9 / 4) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul w404670.le]; norm_num
  unfold w001460
  rw [h1, h2]
  calc Real.sqrt (3 * T ^ (-(9 / 4) : ℝ) + T ^ (-(5 / 2) : ℝ))
      ≤ Real.sqrt ((2 * T ^ (-(9 / 8) : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [h4]; linarith
    _ = 2 * T ^ (-(9 / 8) : ℝ) := Real.sqrt_sq (by positivity)

theorem w649446 {sc : w816080} (w890153 : w648824.w841544 sc) {r : ℕ} {ρ₀ : ℝ≥0} (hρ : (r : ℝ) + ρ₀ ≤ sc.T) :
    ((r : ℝ) + ρ₀) * (2 * w001460 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ))) ≤ w648824.v670591 sc 5 := by
  have w619423 : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w294286 : (4 : ℝ) ^ 9 ≤ sc.T := by
    have a : (4 : ℝ) ^ 9 ≤ 10 ^ 6 := by norm_num
    have b : (10 : ℝ) ^ 6 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact a.trans (b.trans w619423)
  have hT : 1 ≤ sc.T := le_trans (by norm_num) w294286
  have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos hT
  have hw : 0 ≤ (r : ℝ) + ρ₀ := by positivity
  have hk := w183099 hT
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 9 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) w294286 (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have e : ((4 : ℝ) ^ 9) ^ (1 / 9 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [e] at h
  have h5 : sc.T ^ (1 / 9 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hsplit : w648824.v670591 sc 5 = sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
    unfold w648824.v670591; rw [← Real.rpow_add w404670]; norm_num
  have w728137 : sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (-(1 / 8) : ℝ) := by
    rw [show sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-(9 / 8) : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add w404670]; norm_num
  calc ((r : ℝ) + ρ₀) * (2 * w001460 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)))
      ≤ sc.T * (2 * (2 * sc.T ^ (-(9 / 8) : ℝ))) := by
        apply mul_le_mul hρ (by linarith) (by
          have := Real.sqrt_nonneg (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * sc.T ^ (1 / 2 : ℝ))
          unfold w001460; positivity) w404670.le
    _ = 4 * sc.T ^ (-(1 / 8) : ℝ) := by rw [← w728137]; ring
    _ ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
        apply mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
    _ = w648824.v670591 sc 5 := hsplit.symm

end w920300.v173046.w079330
