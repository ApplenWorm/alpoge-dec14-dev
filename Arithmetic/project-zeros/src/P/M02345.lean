module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.w403676.w605819

theorem w595755 (w661683 : ℝ) {k w669257 a H : ℕ} (hk : 1 ≤ k) (w221876 : 1 ≤ w669257) (ha : 1 ≤ a) (hH : 1 ≤ H) {SL : ℝ}
    (w862524 : SL ≤ k * (k * Real.log (2 * H))) :
    (k * (2 * w669257 : ℕ) ^ 2 * Real.log 4 + w661683 * (k * (2 * w669257) : ℕ) * Real.log (2 * (k * (2 * w669257) : ℕ))) +
        Real.log a * (k * w669257) + 2 * (2 * w669257 : ℕ) * SL +
        2 * Real.log (Real.exp 1 * k) * ((2 * w669257 : ℕ) * ((k * (2 * w669257)) : ℕ)) ≤
      (max w661683 0 + 5) * k * (2 * w669257 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        (max w661683 0 + 5) * k ^ 2 * (2 * w669257 : ℕ) * Real.log (2 * a * H * k * (2 * w669257 : ℕ)) := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  have w043364 : (2 : ℝ) ≤ ((2 * w669257 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * w669257)
  have w916026 : (w669257 : ℝ) ≤ ((2 * w669257 : ℕ) : ℝ) := by exact_mod_cast (by omega : w669257 ≤ 2 * w669257)
  have w016648 : (0 : ℝ) ≤ w669257 := by positivity
  have w815254 : (((k * (2 * w669257)) : ℕ) : ℝ) = k * ((2 * w669257 : ℕ) : ℝ) := by push_cast; ring
  have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w119855 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set R : ℝ := ((2 * w669257 : ℕ) : ℝ) with hR
  set L1 := Real.log (Real.exp 1 * k) with w245674
  set L2 := Real.log (2 * a * H * k * R) with w674703
  have w942730 : (1 : ℝ) ≤ k * R := one_le_mul_of_one_le_of_one_le w578897 (by linarith)
  have w927668 : (1 : ℝ) ≤ H * (k * R) := one_le_mul_of_one_le_of_one_le w119855 w942730
  have w619423 : 2 * a * H * k * R = 2 * a * (H * (k * R)) := by ring
  have w288212 : Real.log a ≤ L2 := Real.log_le_log (by linarith) (by rw [w619423]; nlinarith)
  have w266077 : Real.log (2 * H) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * H) * (a * (k * R)) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * (k * R) := one_le_mul_of_one_le_of_one_le w350689 w942730
    nlinarith
  have w882350 : Real.log (2 * (k * R)) ≤ L2 := by
    refine Real.log_le_log (by linarith) ?_
    have : 2 * a * H * k * R = (2 * (k * R)) * (a * H) := by ring
    rw [this]
    have h1 : (1 : ℝ) ≤ a * H := one_le_mul_of_one_le_of_one_le w350689 w119855
    nlinarith
  have w570154 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ L2 := w570154.trans w266077
  have w160814 : 0 ≤ Real.log (2 * (k * R)) := Real.log_nonneg (by linarith)
  have w831488 : 1 ≤ L1 := by
    rw [w245674, Real.log_mul (Real.exp_pos 1).ne' w532320.ne', Real.log_exp]
    linarith [Real.log_nonneg w578897]
  have w455866 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  rw [w815254]
  have e2 : 2 * L1 * (R * (k * R)) = 2 * (k * R ^ 2 * L1) := by ring
  rw [e2]
  have g1 : k * R ^ 2 * Real.log 4 ≤ 3 * (k * R ^ 2 * L1) := by
    have := mul_le_mul_of_nonneg_left (w455866.trans (by linarith : (3 : ℝ) ≤ 3 * L1))
      (by positivity : (0 : ℝ) ≤ k * R ^ 2)
    linarith
  have w058584 : (k : ℝ) * R ≤ k ^ 2 * R := by
    have h : (k : ℝ) ≤ k ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right w532320.le w578897
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hx0 : 0 ≤ k * R * Real.log (2 * (k * R)) := mul_nonneg (by positivity) w160814
  have hx1 : k * R * Real.log (2 * (k * R)) ≤ k ^ 2 * R * L2 := by
    have h1 := mul_le_mul_of_nonneg_left w882350 (by positivity : (0 : ℝ) ≤ k * R)
    have h2 := mul_le_mul_of_nonneg_right w058584 hL2
    linarith
  have g2 : w661683 * (k * R) * Real.log (2 * (k * R)) ≤ max w661683 0 * (k ^ 2 * R * L2) := by
    have h3 := mul_le_mul_of_nonneg_right (le_max_left w661683 0) hx0
    have h4 := mul_le_mul_of_nonneg_left hx1 (le_max_right w661683 0)
    linarith
  have w731638 : Real.log a * (k * w669257) ≤ k ^ 2 * R * L2 := by
    have h1 : (k : ℝ) * w669257 ≤ k ^ 2 * R := (mul_le_mul_of_nonneg_left w916026 w532320.le).trans w058584
    have := mul_le_mul w288212 h1 (by positivity) hL2
    linarith
  have w969539 : 2 * R * SL ≤ 2 * (k ^ 2 * R * L2) := by
    have h1 : SL ≤ k ^ 2 * L2 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w266077 w532320.le) w532320.le
      have e : (k : ℝ) * (k * L2) = k ^ 2 * L2 := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith
  have w120277 : 0 ≤ max w661683 0 * (k * R ^ 2 * L1) := mul_nonneg (le_max_right _ _) (by positivity)
  have w393090 : 0 ≤ k ^ 2 * R * L2 := mul_nonneg (by positivity) hL2
  linarith

end w920300.w403676.w605819
