import Mathlib
set_option autoImplicit false
namespace w675311.w776185.v458626
open Matrix Finset

theorem v015092 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} {y : Fin p → V} (o : Orthonormal ℂ y) (z : Fin p → V) (c : Fin p → ℂ) :
    ‖∑ a, c a • z a‖ ^ 2 ≤ ‖∑ a, c a • y a‖ ^ 2 * ∑ a, ‖z a‖ ^ 2 := by
  have h : ‖∑ a, c a • y a‖ ^ 2 = ∑ a, ‖c a‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), o.inner_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => norm_smul _ _)) 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)

variable {r n : ℕ} {N T : Matrix (Fin r) (Fin r) ℂ}
theorem w033404 (h : N * T - T * N = (-2 : ℂ) • T) : trace (N * (Tᴴ * T - T * Tᴴ)) = 2 * trace (Tᴴ * T) := by
  have h1 : trace (Tᴴ * (N * T - T * N)) = trace (Tᴴ * ((-2 : ℂ) • T)) := by rw [h]
  rw [mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul] at h1
  rw [mul_sub, trace_sub, trace_mul_comm N (Tᴴ * T), ← mul_assoc N T, trace_mul_comm (N * T), mul_assoc Tᴴ T N]
  linear_combination -h1

theorem w876548 {P : ℕ → Matrix (Fin r) (Fin r) ℂ} (h1 : ∑ k ∈ range (n + 1), P k = 1) (h2 : ∀ k, N * P k = ((n : ℂ) - 2 * (k : ℂ)) • P k)
    (h3 : ∀ k, 0 ≤ (trace (P k)).re) : (trace (N * N)).re ≤ (n : ℝ) ^ 2 * r := by
  have e1 : N * N = ∑ k ∈ range (n + 1), ((((n : ℝ) - 2 * k) ^ 2 : ℝ) : ℂ) • P k := by
    rw [← mul_one (N * N), ← h1, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, h2, Matrix.mul_smul, h2, smul_smul, ← sq]
    push_cast
    rfl
  have e2 : (r : ℝ) = ∑ k ∈ range (n + 1), (trace (P k)).re := by
    rw [← Complex.re_sum, ← trace_sum, h1]
    simp
  rw [e1, e2, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have w456038 : (k : ℝ) ≤ n := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact mul_le_mul_of_nonneg_right (by nlinarith) (h3 k)

theorem w067924 {p : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) (c : Fin p → ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ) :
    X * (∑ a, c a • Y a) - (∑ a, c a • Y a) * X = ∑ a, c a • (X * Y a - Y a * X) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, sum_sub_distrib]

theorem v952775 {t a b S : ℝ} (t0 : 0 ≤ t) (S0 : 0 ≤ S) (h1 : 2 * t ≤ a * b) (h2 : a ^ 2 ≤ (n : ℝ) ^ 2 * r) (h3 : b ^ 2 ≤ t * S) :
    4 / ((n : ℝ) + 1) ^ 2 * (t / r) ≤ S := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w575353 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [div_mul_div_comm]
  refine div_le_of_le_mul₀ (by positivity) S0 ?_
  rcases t0.eq_or_lt with rfl | t1
  · rw [mul_zero]
    positivity
  · have h4 := (pow_le_pow_left₀ (by positivity) h1 2).trans ((mul_pow a b 2).trans_le (mul_le_mul h2 h3 (sq_nonneg b) (by positivity)))
    have h5 : 4 * t ≤ (n : ℝ) ^ 2 * (r * S) := le_of_mul_le_mul_left (by linarith) t1
    have w911673 : (n : ℝ) ^ 2 * (r * S) ≤ (n + 1) ^ 2 * (r * S) := mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg w575353 S0)
    linarith

end w675311.w776185.v458626
