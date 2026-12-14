module
public import P.M04769

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w851196

theorem w804529 {n eq₁ G : ℕ} {C₂ w328809 X : ℝ} (hC₂ : 0 ≤ C₂) (w186227 : 0 ≤ w328809) (hL : 700 ≤ Real.log n)
    (h1 : (C₂ + 4 + 2 * w328809) * n * Real.log n ≤ eq₁ * Real.log 2) (w966046 : 0 < X)
    (hX : X ≤ Real.exp 1 * (n : ℝ) ^ w328809) (hG : (G : ℝ) + 1 ≤ C₂ * Real.log n + 2) :
    eq₁ - 3 * (1200 * n) - 6 * n + 3 * (1200 * n) + 6 * n ≤ eq₁ ∧
      (n : ℝ) * Real.log (8 * X) + n ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) * Real.log 2 ∧
      6 * n + (G + 1) * n + 2 * n ≤ eq₁ - 3 * (1200 * n) - 6 * n ∧ n ≤ eq₁ := by
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have w209183 : 0 < Real.log 2 := by linarith
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL; linarith
    · exact_mod_cast h
  have w143865 : (0 : ℝ) ≤ n := hnpos.le
  have w155323 : (n : ℝ) * Real.log 2 ≤ n * 0.6931471808 := mul_le_mul_of_nonneg_left w437485.le w143865
  have w607361 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg w143865 (by linarith)
  have w023729 : 700 * (n : ℝ) ≤ n * Real.log n := by nlinarith
  have w647094 : 0 ≤ C₂ * (n * Real.log n) := mul_nonneg hC₂ w607361
  have w491354 : 0 ≤ w328809 * (n * Real.log n) := mul_nonneg w186227 w607361
  have e1 : (C₂ + 4 + 2 * w328809) * n * Real.log n = C₂ * (n * Real.log n) + 4 * (n * Real.log n) +
      2 * (w328809 * (n * Real.log n)) := by ring
  have hA : (C₂ * (n * Real.log n) + 4000 * n) * Real.log 2 ≤ eq₁ * Real.log 2 := by
    have t1 : C₂ * (n * Real.log n) * Real.log 2 ≤ C₂ * (n * Real.log n) :=
      mul_le_of_le_one_right w647094 (by linarith)
    nlinarith
  have hA' : C₂ * (n * Real.log n) + 4000 * n ≤ eq₁ := le_of_mul_le_mul_right hA w209183
  have hN : 3 * (1200 * n) + 6 * n ≤ eq₁ := by
    have : ((3 * (1200 * n) + 6 * n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) = eq₁ - 3606 * n := by
    rw [Nat.sub_sub, Nat.cast_sub hN]; push_cast; ring
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [hcast]
    have w345303 : Real.log X ≤ 1 + w328809 * Real.log n := by
      have h := Real.log_le_log w966046 hX
      rwa [Real.log_mul (Real.exp_pos 1).ne' (Real.rpow_pos_of_pos hnpos _).ne', Real.log_exp,
        Real.log_rpow hnpos] at h
    have w376869 : Real.log (8 * X) = 3 * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) w966046.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    rw [w376869]
    have w823203 := mul_le_mul_of_nonneg_left w345303 w143865
    nlinarith
  · have : ((6 * n + (G + 1) * n + 2 * n : ℕ) : ℝ) ≤ ((eq₁ - 3 * (1200 * n) - 6 * n : ℕ) : ℝ) := by
      rw [hcast]; push_cast
      have w874698 : ((G : ℝ) + 1) * n ≤ (C₂ * Real.log n + 2) * n := mul_le_mul_of_nonneg_right hG w143865
      nlinarith
    exact_mod_cast this

end w920300.v468098.w784141.w851196
