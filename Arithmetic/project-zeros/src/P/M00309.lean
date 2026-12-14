module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.w196431.w806347

theorem w134498 (W x : ℝ) (hW : 1 ≤ W) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ 25 * W ^ 2 * x ^ (1 / (2 * W)) := by
  have w547309 : 0 < W := by linarith
  have hε : 0 < 1 / (4 * W) := by positivity
  have w463900 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have hy1 : 1 ≤ x ^ (1 / (4 * W)) := Real.one_le_rpow hx hε.le
  have w157548 : x ^ (1 / (4 * W)) / (1 / (4 * W)) = 4 * W * x ^ (1 / (4 * W)) := by
    field_simp
  rw [w157548] at w463900
  have w308160 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 + Real.log x ≤ 5 * W * x ^ (1 / (4 * W)) := by nlinarith
  have h2 : (1 + Real.log x) ^ 2 ≤ (5 * W * x ^ (1 / (4 * W))) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (x ^ (1 / (4 * W))) ^ 2 = x ^ (1 / (2 * W)) := by
    rw [← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ x)]
    congr 1
    field_simp
    norm_num
  calc (1 + Real.log x) ^ 2 ≤ (5 * W * x ^ (1 / (4 * W))) ^ 2 := h2
    _ = 25 * W ^ 2 * (x ^ (1 / (4 * W))) ^ 2 := by ring
    _ = 25 * W ^ 2 * x ^ (1 / (2 * W)) := by rw [h3]

theorem w241017 (W a : ℝ) (k : ℕ) (hW : 1 ≤ W) (ha : 1 ≤ a) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ E : ℝ, 2 ≤ E → ∃ K : ℕ,
      W * (a * Real.exp E ^ k * (1 + Real.log ((K : ℝ) + 1)) ^ 2) ^ W ≤ K ∧
        a * Real.exp E ^ k * ((K : ℝ) + 1) ≤ Real.exp (E ^ c * c) := by
  have w547309 : 0 < W := by linarith
  have w993194 : 0 ≤ Real.log W := Real.log_nonneg hW
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have w356582 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have w569405 : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
  set A : ℝ := Real.log a + Real.log 5 + 2 * Real.log W + 2 * W * (Real.log 25 + 2 * Real.log W + Real.log a)
    with hA
  set B : ℝ := (k : ℝ) + 2 * W * k with hB
  have w671926 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B + 1, by linarith, fun E hE => ?_⟩
  set Q : ℝ := a * Real.exp E ^ k with hQ
  have w146387 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have w307765 : 0 < Q := by linarith
  set M : ℝ := W * (25 * W ^ 2 * Q) ^ W with hM
  have hb1 : 1 ≤ 25 * W ^ 2 * Q := by nlinarith
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hW (Real.one_le_rpow hb1 w547309.le)
  clear_value M
  clear_value Q
  refine ⟨⌈2 * M ^ 2⌉₊ + 1, ?_, ?_⟩
  · push_cast
    set K : ℝ := (⌈2 * M ^ 2⌉₊ : ℝ) + 1 with hK
    have w053812 : 2 * M ^ 2 + 1 ≤ K := by have := Nat.le_ceil (2 * M ^ 2); linarith
    have hK1 : 1 ≤ K + 1 := by nlinarith
    have hsq := w134498 W (K + 1) hW hK1
    have w308160 : 0 ≤ (1 + Real.log (K + 1)) ^ 2 := sq_nonneg _
    have h3 : Q * (1 + Real.log (K + 1)) ^ 2 ≤ 25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W)) := by
      have := mul_le_mul_of_nonneg_left hsq w307765.le
      linarith
    have h4 : (Q * (1 + Real.log (K + 1)) ^ 2) ^ W ≤ (25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W))) ^ W :=
      Real.rpow_le_rpow (by positivity) h3 w547309.le
    have h5 : (25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W))) ^ W =
        (25 * W ^ 2 * Q) ^ W * Real.sqrt (K + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
        Real.sqrt_eq_rpow]
      congr 2
      field_simp
    have ht := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ K + 1)
    have w846707 := Real.sqrt_nonneg (K + 1)
    have w911673 : M * Real.sqrt (K + 1) ≤ K := by
      by_contra hc
      push Not at hc
      have w646646 : 0 ≤ M := by linarith
      have : K ^ 2 < (M * Real.sqrt (K + 1)) ^ 2 := by
        have hK0 : 0 ≤ K := by linarith
        nlinarith
      rw [mul_pow, ht] at this
      nlinarith
    calc W * (Q * (1 + Real.log (K + 1)) ^ 2) ^ W
        ≤ W * ((25 * W ^ 2 * Q) ^ W * Real.sqrt (K + 1)) := by
          rw [← h5]
          exact mul_le_mul_of_nonneg_left h4 w547309.le
      _ = M * Real.sqrt (K + 1) := by rw [hM]; ring
      _ ≤ K := w911673
  · push_cast
    have hKu : (⌈2 * M ^ 2⌉₊ : ℝ) < 2 * M ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have w438255 : (⌈2 * M ^ 2⌉₊ : ℝ) + 1 + 1 ≤ 5 * M ^ 2 := by nlinarith
    have w119461 : Real.log Q = Real.log a + k * E := by
      rw [hQ, Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_exp]
    have w260099 : Real.log M = Real.log W + W * (Real.log 25 + 2 * Real.log W + Real.log Q) := by
      rw [hM, Real.log_mul w547309.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) w307765.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have w463900 : Real.log (Q * (5 * M ^ 2)) = A + B * E := by
      rw [Real.log_mul w307765.ne' (by positivity), Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by positivity),
        Real.log_pow, w260099, w119461, hA, hB]
      push_cast
      ring
    have w131366 : E ≤ E ^ (A + B + 1) := by
      calc E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
        _ ≤ E ^ (A + B + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc Q * ((⌈2 * M ^ 2⌉₊ : ℝ) + 1 + 1) ≤ Q * (5 * M ^ 2) := mul_le_mul_of_nonneg_left w438255 w307765.le
      _ = Real.exp (A + B * E) := by rw [← w463900, Real.exp_log (by positivity)]
      _ ≤ Real.exp (E ^ (A + B + 1) * (A + B + 1)) := by
          apply Real.exp_le_exp.2
          have w400209 : (1 : ℝ) ≤ E := by linarith
          nlinarith

end w920300.w196431.w806347

end
