import P.M74642

namespace w403962.w233010.w854193

private lemma w984481 (n c : ℕ) (hc : 4 ≤ c)
    (hx : (n : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 c))) :
    (w351061.w719260 2 n : ℝ) ≤ Real.log c := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have w831488 : (2 : ℝ) ≤ Real.logb 2 c := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hc0]
    norm_num
    exact_mod_cast hc
  have w331903 : 0 < Real.logb 2 (Real.logb 2 c) := Real.logb_pos one_lt_two (by linarith)
  have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (Real.logb 2 c) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two w331903]
    push_cast
    exact hx
  rw [Real.rpow_natCast] at h2
  have h3 : (2 : ℝ) ^ (((2 ^ (n + 1) : ℕ) : ℝ)) ≤ Real.logb 2 c := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    push_cast
    exact h2
  rw [Real.rpow_natCast] at h3
  have hM : w351061.w719260 2 n = 2 ^ 2 ^ n := by simp [w351061.w719260]
  have hsq : (2 : ℝ) ^ 2 ^ (n + 1) = ((2 : ℝ) ^ 2 ^ n) ^ 2 := by
    rw [pow_succ, pow_mul]
  have hM2 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  have w463900 : Real.log c = Real.log 2 * Real.logb 2 c := by
    rw [← Real.log_div_log]
    field_simp
  have w667311 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [hM, w463900]
  push_cast
  rw [hsq] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans (by norm_num) w667311))]

theorem w293536 : w925023 := by
  intro A C hA w062432 a b c ha hb hab habc hc hx
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have w846386 : 0 < Real.log c := Real.log_pos hc1
  have w486708 : 0 ≤ Real.log (w351061.w856042 (a * b * c)) := Real.log_natCast_nonneg _
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  set x := Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) with w099048
  have hd : 0 < x - ((A + C + 1 : ℕ) : ℝ) := by linarith
  rw [le_div_iff₀ hd]
  set j := ⌊(x - C - 1) / A⌋₊ with w882727
  have w036682 : x - ((A + C + 1 : ℕ) : ℝ) < A * j := by
    have := (div_lt_iff₀ hA').1 (Nat.lt_floor_add_one ((x - C - 1) / A))
    push_cast
    linarith
  rcases lt_or_ge j 2 with hj | hj
  · have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hxA : x - ((A + C + 1 : ℕ) : ℝ) ≤ A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxA w846386.le,
      mul_le_mul_of_nonneg_right (show Real.log c - Real.log
          (w351061.w856042 (a * b * c)) ≤ Real.log c by linarith)
        hd.le]
  · obtain ⟨B, hB, hR⟩ := w062432 j hj
    have hfl : (j : ℝ) ≤ (x - C - 1) / A := Nat.floor_le
        (div_nonneg (by push_cast at hx; linarith) hA'.le)
    have hn : ((A * j + C : ℕ) : ℝ) + 1 ≤ x := by
      have := (le_div_iff₀ hA').1 hfl
      push_cast
      linarith
    have w406254 : (B : ℝ) ≤ Real.log c :=
      le_trans (by exact_mod_cast hB) (w984481 (A * j + C) c hc hn)
    have hR' := hR a b c ha hb hab habc w406254
    have w569242 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have e : (1 - 1 / (j : ℝ)) * Real.log c * j = Real.log c * j - Real.log c := by
      field_simp
    have w319989 : (Real.log c - Real.log (w351061.w856042 (a * b * c))) * j < Real.log c := by
      nlinarith [mul_lt_mul_of_pos_right hR' w569242]
    rcases le_or_gt (Real.log c - Real.log (w351061.w856042 (a * b * c))) 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left w036682.le hD.le, mul_le_mul_of_nonneg_left w319989.le hA'.le]

end w403962.w233010.w854193
