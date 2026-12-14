module
public import P.M94209

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

theorem w484953 : w913195 := by
  intro n q m hm w516914 hmn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    positivity
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have w255358 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast w516914
  have hmn' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have w463900 : Real.log ((2 * n + 1) ^ (2 * n) * q ^ m : ℝ) =
      (2 * n : ℕ) * Real.log (2 * n + 1) + m * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [w463900]
  push_cast
  have h1 : Real.log (2 * n + 1 : ℝ) ≤ 2 * n := by
    have := Real.log_le_sub_one_of_pos (x := 2 * (n : ℝ) + 1) (by positivity)
    linarith
  have w860464 : 0 ≤ Real.log (2 * n + 1 : ℝ) := Real.log_nonneg (by linarith)
  have h2 : Real.log q ≤ n := by
    have := Real.log_le_sub_one_of_pos (x := (q : ℝ)) (by linarith)
    linarith
  have h2' : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg w255358
  have hx : (q : ℝ) / m ≤ n := by
    rw [div_le_iff₀ w944736]
    nlinarith
  have hxm : (q : ℝ) / m * m = q := div_mul_cancel₀ _ w944736.ne'
  have hsplit : (q : ℝ) / m * (2 * n * Real.log (2 * n + 1) + m * Real.log q) =
      (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) + (q : ℝ) / m * m * Real.log q := by ring
  rw [hsplit, hxm]
  have hA : (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) ≤ n * (2 * n) * (2 * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) h1 w860464 (by positivity)
  have hB : (q : ℝ) * Real.log q ≤ n * n := mul_le_mul hqn' h2 h2' hn
  nlinarith [hn, sq_nonneg (n : ℝ)]

end w439130.v861911.w063824
