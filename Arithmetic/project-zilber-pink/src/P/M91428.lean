import Mathlib
set_option autoImplicit false
namespace w399838.W.w497877

theorem w371024 (n K : ℕ) : ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 2 ^ (n ^ 2 + 2 * n + 5) := by
  set q := Real.exp (-(1 / 2 : ℝ)) with hq
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have w087246 : q ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have e : q * Real.exp (1 / 2) = 1 := by rw [hq, ← Real.exp_add]; norm_num
    have := mul_le_mul_of_nonneg_left h q0
    linarith
  have E : Real.exp (5 / 4 : ℝ) ≤ 9 := by
    have h1 : Real.exp (5 / 4) ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_three
    have h4 := Real.exp_pos 1
    nlinarith
  have term : ∀ k : ℕ, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k) ≤ 4 ^ n * n.factorial * Real.exp (5 / 4) * q ^ k := by
    intro k
    have t0 : (0 : ℝ) ≤ (2 * (k + 1 : ℝ) + 3) / 4 := by positivity
    have f := Real.pow_div_factorial_le_exp _ t0 n
    have w548667 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have w182631 : (0 : ℝ) < 4 ^ n := by positivity
    rw [div_le_iff₀ w548667, div_pow, div_le_iff₀ w182631] at f
    have w770129 : q ^ k = Real.exp (-(k : ℝ) / 2) := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
    have w221971 : Real.exp ((2 * (k + 1 : ℝ) + 3) / 4) * Real.exp (-k) = Real.exp (5 / 4) * Real.exp (-(k : ℝ) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [w770129]
    calc (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k)
        ≤ (Real.exp ((2 * (k + 1 : ℝ) + 3) / 4) * n.factorial * 4 ^ n) * Real.exp (-k) := by gcongr
      _ = 4 ^ n * n.factorial * (Real.exp ((2 * (k + 1 : ℝ) + 3) / 4) * Real.exp (-k)) := by ring
      _ = 4 ^ n * n.factorial * Real.exp (5 / 4) * Real.exp (-(k : ℝ) / 2) := by rw [w221971]; ring
  have w281695 : ∑ k ∈ Finset.range K, q ^ k ≤ 3 := by
    have s := summable_geometric_of_lt_one q0 (by linarith)
    have h := s.sum_le_tsum (Finset.range K) fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one q0 (by linarith)] at h
    have h3 : (1 / 3 : ℝ) ≤ 1 - q := by linarith
    calc _ ≤ (1 - q)⁻¹ := h
      _ ≤ (1 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 3 := by norm_num
  have f1 : (n.factorial : ℝ) ≤ 2 ^ (n ^ 2) := by
    have : n.factorial ≤ 2 ^ (n ^ 2) := (Nat.factorial_le_pow n).trans (by
      rw [sq, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    exact_mod_cast this
  have w182631 : (4 : ℝ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have a0 : (0 : ℝ) ≤ 2 ^ (2 * n) := by positivity
  have a1 : (0 : ℝ) ≤ n.factorial := by positivity
  have a2 : (0 : ℝ) ≤ Real.exp (5 / 4) := by positivity
  calc ∑ k ∈ Finset.range K, (2 * (k + 1 : ℝ) + 3) ^ n * Real.exp (-k)
      ≤ ∑ k ∈ Finset.range K, 4 ^ n * n.factorial * Real.exp (5 / 4) * q ^ k := Finset.sum_le_sum fun k _ => term k
    _ = 4 ^ n * n.factorial * Real.exp (5 / 4) * ∑ k ∈ Finset.range K, q ^ k := by rw [Finset.mul_sum]
    _ ≤ 4 ^ n * n.factorial * 9 * 3 := by gcongr
    _ = 27 * (2 ^ (2 * n) * n.factorial) := by rw [w182631]; ring
    _ ≤ 27 * (2 ^ (2 * n) * 2 ^ (n ^ 2)) := by gcongr
    _ ≤ 2 ^ (n ^ 2 + 2 * n + 5) := by
      rw [pow_add, pow_add]
      have : (0 : ℝ) ≤ 2 ^ (2 * n) * 2 ^ (n ^ 2) := by positivity
      nlinarith
end w399838.W.w497877
