module
public import P.M40988
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.v088177

theorem w913043 (y : ℝ) : y * w155627 y = 1 - (max (1 - y) 0) ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · norm_num [w155627]
  · rw [w155627, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hy

theorem w750538 {y : ℝ} (hy : 0 < y) : 0 ≤ w155627 y := by
  have h1 : max (1 - y) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h4 : (max (1 - y) 0) ^ 4 ≤ 1 := pow_le_one₀ (le_max_right _ _) h1
  exact div_nonneg (by linarith) hy.le

theorem w735965 {y : ℝ} (hy : 0 < y) : w155627 y ≤ 4 := by
  rw [w155627, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    norm_num
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg (y - 2))]

theorem w362840 : Monotone fun y : ℝ => y * w155627 y := by
  intro a b hab
  simp only [w913043]
  have h : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max (by linarith) le_rfl
  have h4 : (max (1 - b) 0) ^ 4 ≤ (max (1 - a) 0) ^ 4 := pow_le_pow_left₀ (le_max_right _ _) h 4
  linarith

end w883580.v088177
