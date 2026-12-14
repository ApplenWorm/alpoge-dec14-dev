module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w883580.Field.v690086.w993584.w701696

theorem w487912 {w465045 : ℝ} (hT : 100 ≤ w465045) : 100 ≤ w465045 ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem w372181 {w465045 : ℝ} (hT : 100 ≤ w465045) {a b : ℤ} (hab : a + 1 ≤ b) : w465045 ^ a ≤ w465045 ^ b / 100 := by
  have h0 : 0 < w465045 := by linarith
  have h1 : w465045 ^ a = w465045 ^ b * w465045 ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : w465045 ^ (a - b) ≤ w465045 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : w465045 ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ w465045 ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem w071272 (w465045 : ℝ) (n : ℤ) : (w465045 ^ 30) ^ n = w465045 ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem w972741 {w465045 x : ℝ} (hT : 100 ≤ w465045) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ w465045 ^ 6) :
    (x + 1) * (w465045 ^ 30) ^ (-8 : ℤ) ≤ w465045 ^ (-200 : ℤ) := by
  have h0 : 0 < w465045 := by linarith
  have hx3 : x ≤ w465045 ^ 3 := by
    by_contra h
    push_neg at h
    have : (w465045 ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ w465045 ^ (4 : ℤ) := by
    have e : w465045 ^ 4 = w465045 ^ 3 * w465045 := pow_succ w465045 3
    have w042049 : 1 ≤ w465045 ^ 3 := one_le_pow₀ (by linarith)
    have : w465045 ^ 3 + 1 ≤ w465045 ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ w465045 ^ (4 : ℕ) by linarith)
  rw [w071272]
  have h5 : w465045 ^ (4 : ℤ) * w465045 ^ (30 * -8 : ℤ) = w465045 ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have w911673 := w372181 hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ w465045 ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have w376869 : 0 ≤ w465045 ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem w301840 {w465045 β : ℝ} (hT : 100 ≤ w465045) (hβ : 0 ≤ β) :
    20 * β * (w465045 ^ 30) ^ (-20 : ℤ) ≤ β * w465045 ^ (-140 : ℤ) := by
  have h0 : 0 < w465045 := by linarith
  rw [w071272, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := w372181 hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ w465045 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem w036505 {w465045 β t x : ℝ} (hT : 100 ≤ w465045) (w846707 : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ w465045 ^ 6) : t * (x + 1) * (w465045 ^ 30) ^ (-8 : ℤ) ≤ β * w465045 ^ (-140 : ℤ) := by
  have h0 : 0 < w465045 := by linarith
  have h1 := w972741 hT hx0 hx
  have h2 := w372181 hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ w465045 ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (w465045 ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (w465045 ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (w465045 ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * w465045 ^ (-140 : ℤ) := by nlinarith

theorem w624726 {w465045 β w174256 : ℝ} (hT : 100 ≤ w465045) (hβ : 0 ≤ β) (w801633 : 0 ≤ w174256)
    (w820497 : w174256 ≤ β * w465045 ^ 2) : w465045 ^ (-40 : ℤ) * w174256 ≤ β := by
  have h0 : 0 < w465045 := by linarith
  have h1 : w465045 ^ (-40 : ℤ) * w465045 ^ (2 : ℤ) = w465045 ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : w465045 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ w465045 ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (w465045 ^ (2 : ℤ)) = w465045 ^ 2 := by norm_cast
  calc w465045 ^ (-40 : ℤ) * w174256 ≤ w465045 ^ (-40 : ℤ) * (β * w465045 ^ 2) := mul_le_mul_of_nonneg_left w820497 h3
    _ = β * (w465045 ^ (-40 : ℤ) * w465045 ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem w668889 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have w404670 : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos w404670
  push_cast at h2
  nlinarith

end w883580.Field.v690086.w993584.w701696
