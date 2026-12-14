module
public import P.M82168

public section

namespace w387988.w902596

theorem w548847 : w887841 := by
  intro n B T hT h
  have w404670 : (0 : ℝ) < T := by exact_mod_cast hT
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have w354342 : Real.exp (2 * T) ≤ 8 ^ T := by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ T
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h1 : (2 * T : ℝ) ^ n ≤ 8 ^ T * (B * T ^ n) := by
    have h2 := Real.pow_div_factorial_le_exp (2 * T : ℝ) (by positivity) n
    rw [div_le_iff₀ hfac] at h2
    have h3 : (n.factorial : ℝ) ≤ B * T ^ n := by exact_mod_cast h
    exact h2.trans (mul_le_mul w354342 h3 hfac.le (by positivity))
  have h2 : (2 : ℝ) ^ n ≤ 8 ^ T * B := by
    rw [mul_pow, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h3 : 2 ^ n ≤ 2 ^ (3 * T) * B := by
    rw [pow_mul]
    exact_mod_cast h2
  rcases le_or_gt n (3 * T) with hn | hn
  · omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    rw [pow_add] at h3
    have h4 : 2 ^ m ≤ B := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have := Nat.le_log_of_pow_le (by norm_num) h4
    omega

end w387988.w902596
