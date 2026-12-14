import Mathlib
import P.M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w733392.w556726.w080870

open w733392.w556726

theorem w106931 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.w687699 ℓ * w445784 ℓ / A.w545725 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.w687699, A.w545725, w445784, w407988]
  push_cast
  field_simp
  ring

theorem w969085 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.w687699 ℓ * w445784 ℓ / A.w545725 ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.w687699, A.w545725, w445784, w407988]
  push_cast
  field_simp
  ring

theorem w509452 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.w687699 ℓ * w445784 ℓ / A.w545725 ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.w687699, A.w545725, w445784, w407988]
  push_cast
  field_simp
  ring

theorem w014013 (ℓ : ℕ) : A.w687699 ℓ * w445784 ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.w687699, w445784, w407988]
  push_cast
  ring

end w733392.w556726.w080870

namespace w733392.w556726

open w733392.w556726.w080870

theorem w988066 : w733392.w556726.A.w389014 := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [w969085 ℓ h1]
    push_cast
    linarith
  · rw [w509452 ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem w858120 : w733392.w556726.A.w551990 := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have w262360 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [w509452 ℓ h1] at hn1
  set q : ℝ := A.w687699 ℓ * w445784 ℓ with hq
  have w221290 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := w014013 ℓ
  have w094685 : 6 ≤ q := by
    rw [w221290]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.w064955 ℓ / A.v874003 ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.w064955, A.v874003, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (w445784 ℓ * w407988 ℓ ^ 4) = Real.exp ((w445784 ℓ * w407988 ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have w455866 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have w203211 := Real.log_two_gt_d9
  have hT : ((w445784 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [w445784, w407988]
    push_cast
    ring
  have hD : ((w407988 ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [w407988]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have w143865 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have w671926 : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with w842274
  have w256832 : 0 < L ^ 28 := by positivity
  have w050316 : 0 < L ^ 53 := by positivity
  have w643367 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have w258206 : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left w258206 (by positivity)
    rw [← w221290]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 w671926
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have w694113 : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, w694113]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left w643367 w050316.le) w203211.le (by norm_num) (by positivity)
  nlinarith

end w733392.w556726
