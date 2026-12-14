import P.M67267

namespace w439130.v861911.w428741

private theorem w193094 (r n : ℕ) : Real.log (w110606 r n) ≤ r * ((w036954 r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (w036954 r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold w110606
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem w403540 (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * w492694 n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold w492694
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem w180311 : w148550 := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ w110606 r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * w492694 n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * w492694 n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold w492694; positivity)
    exact_mod_cast this
  have w633280 := w193094 r n
  have w194647 := w403540 r n hn hr
  have w594416 : 0 ≤ Real.log (w110606 r n) := Real.log_nonneg hR
  unfold w086699
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * w492694 n : ℕ) : ℝ)
  have h1 : (w110606 r n : ℝ) * Real.log (w110606 r n) ≤ w110606 r n * (r * ((w036954 r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left w633280 (by positivity)
  have h2 : ((r * w177551 r n * w110606 r n : ℕ) : ℝ) * Real.log K ≤
      ((r * w177551 r n * w110606 r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left w194647 (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end w439130.v861911.w428741
