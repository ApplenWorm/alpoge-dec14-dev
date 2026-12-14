module

public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548.w621432

open w883580 w357961

theorem w799947 {sc : w816080} (hT : w648824.w841544 sc) {κ m : ℕ} {B N : ℝ} (hN : 0 < N) (hB₀ : 0 ≤ B)
    (hBN : B * sc.T ^ 4 ≤ N) (hκ : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∑ _i ∈ Finset.range m, 2 * w001460 (κ * (m + 1) * B / N) (κ * (m + 1) * Real.log 3) ≤ w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w859713 : (36 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (36 : ℝ) ≤ 10 ^ 2)
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 5000)) hT.1)
  have w032394 : w648824.v670591 sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, w032394]
  rcases Nat.eq_zero_or_pos κ with w336326 | w336326
  · subst w336326
    have w532320 : w001460 0 0 = 0 := by
      unfold w001460
      rw [Real.zero_rpow (by norm_num)]
      simp
    simp only [Nat.cast_zero, zero_mul, zero_div, w532320, mul_zero]
    exact (Real.rpow_pos_of_pos w404670 _).le
  have hu1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast w336326
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr w169478) (by linarith : (0 : ℝ) ≤ m + 1)]
  have hS : (κ : ℝ) * (m + 1) ≤ sc.T := hκ.trans hu1
  have hS0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
  have w357792 : B / N ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hN]
    have w216720 : 0 < sc.T ^ 4 := by positivity
    calc B = B * sc.T ^ 4 * (sc.T ^ 4)⁻¹ := by field_simp
      _ ≤ N * (sc.T ^ 4)⁻¹ := by gcongr
      _ = (sc.T ^ 4)⁻¹ * N := mul_comm _ _
  have w551961 : 0 ≤ (κ : ℝ) * (m + 1) * B / N := by positivity
  have hτ : (κ : ℝ) * (m + 1) * B / N ≤ sc.T ^ (-3 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N = ((κ : ℝ) * (m + 1)) * (B / N) := by ring
      _ ≤ sc.T * (sc.T ^ 4)⁻¹ := mul_le_mul hS w357792 (div_nonneg hB₀ hN.le) w404670.le
      _ = sc.T ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
        field_simp
  have w822509 : ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-2 : ℝ) := by
    calc ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = sc.T ^ ((-3 : ℝ) * (3 / 4)) := (Real.rpow_mul w404670.le _ _).symm
      _ ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w491648 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have w836499 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hh : (κ : ℝ) * (m + 1) * Real.log 3 ≤ 2 * sc.T := by
    calc (κ : ℝ) * (m + 1) * Real.log 3 ≤ sc.T * 2 := mul_le_mul hS w491648 w836499 w404670.le
      _ = 2 * sc.T := mul_comm _ _
  have w767044 : 0 ≤ (κ : ℝ) * (m + 1) * Real.log 3 := mul_nonneg hS0 w836499
  have w673009 : (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 2 * sc.T ^ (-2 : ℝ) := by
    calc (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3) ≤ sc.T ^ (-3 : ℝ) * (2 * sc.T) :=
          mul_le_mul hτ hh w767044 (Real.rpow_nonneg w404670.le _)
      _ = 2 * (sc.T ^ (-3 : ℝ) * sc.T) := by ring
      _ = 2 * sc.T ^ (-2 : ℝ) := by
        rw [← Real.rpow_add_one w404670.ne']
        norm_num
  have hk : w001460 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) ≤ 3 * sc.T ^ (-1 : ℝ) := by
    unfold w001460
    have hsq : (3 * sc.T ^ (-1 : ℝ)) ^ 2 = 9 * sc.T ^ (-2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-1 : ℝ)) 2, ← Real.rpow_mul w404670.le]
      norm_num
    have h2 := Real.rpow_nonneg w404670.le (-2 : ℝ)
    calc Real.sqrt (3 * ((κ : ℝ) * (m + 1) * B / N) ^ ((3 : ℝ) / 4) +
          (κ : ℝ) * (m + 1) * B / N * ((κ : ℝ) * (m + 1) * Real.log 3))
        ≤ Real.sqrt ((3 * sc.T ^ (-1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 3 * sc.T ^ (-1 : ℝ) := Real.sqrt_sq (by positivity)
  have w532320 : 0 ≤ w001460 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3) := Real.sqrt_nonneg _
  have w911673 : (6 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have w727708 : (6 : ℝ) = (36 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [w727708]
    exact Real.rpow_le_rpow (by norm_num) w859713 (by norm_num)
  calc (m : ℝ) * (2 * w001460 ((κ : ℝ) * (m + 1) * B / N) ((κ : ℝ) * (m + 1) * Real.log 3))
      ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (3 * sc.T ^ (-1 : ℝ))) :=
        mul_le_mul hm (by linarith) (by positivity) (by positivity)
    _ = 6 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by ring
    _ ≤ sc.T ^ ((1 : ℝ) / 2) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_right w911673 (by positivity)
    _ = sc.T ^ ((1 : ℝ) / 2 + 1 / 1000 + (-1)) := by rw [Real.rpow_add w404670, Real.rpow_add w404670]; ring
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)

end w920300.Filter.w065548.w621432

end
