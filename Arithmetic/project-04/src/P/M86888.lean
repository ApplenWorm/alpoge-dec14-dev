module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w242116 {η q h L S : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hq : 10 ^ 40 * (L ^ 3 + 1) ≤ η * q) (hS : q * S ≤ 10 ^ 36 * (h + L ^ 3)) :
    S ≤ η / 10 ^ 4 * (h + 1) := by
  have w546151 : 0 < η * q := lt_of_lt_of_le (by positivity) hq
  have w190203 : 0 < q := pos_of_mul_pos_right w546151 hη.le
  have w643367 : 0 ≤ L ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ w190203
  have h1 : q * (S * 10 ^ 4) ≤ 10 ^ 40 * (h + L ^ 3) := by nlinarith
  have h2 : h + L ^ 3 ≤ (L ^ 3 + 1) * (h + 1) := by nlinarith
  have h3 : 10 ^ 40 * ((L ^ 3 + 1) * (h + 1)) ≤ η * q * (h + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith

theorem w639643 {κ : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) :
    κ * (5 / 6 + 2 / ⌈8 / (1 - 5 * κ / 6)⌉₊ + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤
      1 - 3 * (1 - 5 * κ / 6) / 5 := by
  set η : ℝ := 1 - 5 * κ / 6 with w237852
  have w458178 : 0 < η := by rw [w237852]; linarith
  set M : ℕ := ⌈8 / η⌉₊ with w588167
  have hM : 8 / η ≤ (M : ℝ) := Nat.le_ceil _
  have w394474 : 8 ≤ (M : ℝ) * η := (div_le_iff₀ w458178).mp hM
  have w931902 : 0 < (M : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  have ht : (2 : ℝ) / M ≤ η / 4 := by
    rw [div_le_iff₀ w931902]
    nlinarith
  have w336326 : 0 ≤ κ := by linarith
  have w456038 : κ * (2 / M) ≤ κ * (η / 4) := mul_le_mul_of_nonneg_left ht w336326
  have w475049 : κ * (η / 4) ≤ 6 / 5 * (η / 4) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  have w303567 : κ * (2 * (η / 10 ^ 4)) ≤ 6 / 5 * (2 * (η / 10 ^ 4)) :=
    mul_le_mul_of_nonneg_right hκ.le (by positivity)
  rw [mul_add, mul_add]
  linarith

theorem w080235 {p : ℕ} (hp : p.Prime) {η : ℝ} (hη : η ≤ 1)
    (h : 10 ^ 40 * (log p ^ 3 + 1) ≤ η * (p : ℝ) ^ (1 / 4 : ℝ)) : 1 ≤ log p := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hp2.eq_or_lt with h2 | h3
  · exfalso
    have hp' : (p : ℝ) = 2 := by exact_mod_cast h2.symm
    have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by rw [hp']; norm_num)
    have w317100 : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    have hr : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) (by rw [hp']; norm_num)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hr0 : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hle : η * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_of_le_one_left hr0 hη
    nlinarith
  · have w977972 : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [Real.le_log_iff_exp_le (by    linarith)]
    linarith [Real.exp_one_lt_d9]

theorem w305711 : log (1728 : ℝ) < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have w462571 : (2.7 : ℝ) ^ 8 < exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have w376869 : exp 1 ^ 8 = exp 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← w376869]
  linarith [show (1728 : ℝ) < 2.7 ^ 8 by norm_num]

end w387988
