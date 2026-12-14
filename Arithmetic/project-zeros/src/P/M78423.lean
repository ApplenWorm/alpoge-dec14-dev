module

public import P.M93831

@[expose] public section

noncomputable section

namespace w920300.w636875.w680706.w557574

set_option maxHeartbeats 800000 in
theorem w301640 {C T S M β n z t L D W ε w924442 w208879 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (w055033 : z ≤ S) (hST : S ^ 40 ≤ T) (w874779 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (w846707 : 0 ≤ t) (ht : t ≤ 2 * n * β) (w262360 : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1)
    (w116903 : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (w985184 : w924442 ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (w414347 : 0 ≤ w208879) (w515559 : w208879 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (w593010 : 0 ≤ Rx) (w753572 : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (w924442 + w208879 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have w333658 : 0 < z := by linarith
  have hz' : z ≠ 0 := w333658.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have w639091 : 0 < S ^ 10 := pow_pos hS0 10
  have w259586 : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have w857782 : 1 ≤ T := le_trans w259586 hST
  have w404670 : 0 < T := by linarith
  have w216720 : 1 ≤ T ^ 4 := one_le_pow₀ w857782
  have w814361 : 0 < β := by linarith
  have w646646 : 0 < M := by linarith
  have w143865 : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos w646646 w814361
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le w333658.le
  have w277446 : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 w143865.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have w649607 : 0 ≤ t * L := mul_nonneg w846707 w262360
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg w143865.le w814361.le) w333658.le
    linarith
  have w262778 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL w262360 (by linarith)
    linarith
  have w103441 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ w333658.le w055033 2
  have w427942 : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq w333658.le
  have w483146 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have w630804 : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq w646646.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt w646646.le]
  have w307765 : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have w536166 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul w427942 w630804 (Real.sqrt_nonneg _) w333658.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ w103441 (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have w478572 : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have w456038 : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w427942 w646646.le) hε0
    have w475049 := mul_le_mul w262778 w456038 (mul_nonneg hε0 (mul_nonneg w646646.le w483146)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have w836303 : t * L * w924442 ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left w985184 w649607
    linarith
  have w941848 : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have w188328 : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ w333658.le w055033 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have w767817 : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have w481279 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg w333658.le 3)
    linarith
  have w234203 : 0 < Real.sqrt T := Real.sqrt_pos.2 w404670
  have w846498 : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right w262778 (div_nonneg (by linarith) w234203.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ w234203]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq w333658.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have w503105 : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have w722820 : w208879 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul w646646.le] at w515559
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) w316566
    linarith
  have w594193 : w208879 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ w414347 w722820 2
    rw [mul_pow, Real.sq_sqrt w646646.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 w646646.le
    linarith
  have w421300 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg w333658.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg w333658.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ w333658.le w055033 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have w367609 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have w678560 : t * L * (w208879 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (w208879 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul w262778 (div_le_div_of_nonneg_right w594193 (by positivity))
            (div_nonneg (sq_nonneg w208879) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ w639091]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have w939206 : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le w639091 h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have w434554 : 0 ≤ o + 1 / T := by positivity
  have w009958 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS w262778 w649607 hS0.le
    have a2 := mul_le_mul a1 w939206 w434554 (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 w536166 w307765 (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have w560602 : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have w236181 : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ w333658.le w055033 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have w116260 : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left w236181 w646646.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have w966046 : 0 < R + Rx + 4 := by linarith
  have w029736 : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have w550455 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans w103441 (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) w333658.le
    linarith
  have w463900 : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right w029736 w404670.le
      have h2 := mul_le_mul_of_nonneg_right w550455 (pow_nonneg w404670.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos w404670
    push_cast at h2
    linarith
  have w823810 : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) w857782 zero_le_one (by linarith)
      linarith)
  have w003379 : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul w029736 w463900 w823810 (by positivity)
    have w650175 : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans w103441 (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) w333658.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right w650175 (pow_nonneg w404670.le 3)
    have h5 := le_mul_of_one_le_left w814361.le hM1
    have w911673 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have w089285 : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end w920300.w636875.w680706.w557574

end
