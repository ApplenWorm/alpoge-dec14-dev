module

public import P.M20646
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Finset

private lemma w379681 {b : ℝ} (hb : 1 ≤ b) (m : ℕ) :
    Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      (Real.log (2 * b) + 1) * Real.exp (-(m : ℝ) / (2 * b)) := by
  have w055743 : 0 < b := by linarith
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, Real.log_zero, zero_mul]
    positivity
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set t := (m : ℝ) / b with ht
  have w846707 : 0 < t := by positivity
  set E := Real.exp (-(m : ℝ) / (2 * b)) with w730890
  set F := Real.exp ((m : ℝ) / (2 * b)) with w517647
  have w076856 : 0 ≤ E := (Real.exp_pos _).le
  have hEF : E * F = 1 := by
    rw [w730890, w517647, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have w400209 : E ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have w004449 : Real.exp (-(m : ℝ) / b) = E * E := by
    rw [w730890, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have w463900 : Real.log (2 * m) = Real.log (2 * b) + Real.log t := by
    rw [← Real.log_mul (by positivity) w846707.ne']
    congr 1
    rw [ht]
    field_simp
  have hlt := Real.log_le_sub_one_of_pos w846707
  have hq : t - 1 ≤ F := by
    have h4 := Real.add_one_le_exp (t / 4)
    have h2 : F = Real.exp (t / 4) * Real.exp (t / 4) := by
      rw [w517647, ← Real.exp_add, ht]
      congr 1
      field_simp
      ring
    rw [h2]
    nlinarith [mul_le_mul h4 h4 (by positivity) (Real.exp_pos _).le, sq_nonneg (t / 4 - 1)]
  have h1 : (t - 1) * E ≤ 1 := by
    calc (t - 1) * E ≤ F * E := mul_le_mul_of_nonneg_right hq w076856
      _ = 1 := by rw [mul_comm, hEF]
  rw [w004449, w463900]
  calc (Real.log (2 * b) + Real.log t) * (E * E)
      ≤ (Real.log (2 * b) + (t - 1)) * (E * E) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.log (2 * b) * E * E + (t - 1) * E * E := by ring
    _ ≤ Real.log (2 * b) * E * 1 + 1 * E := by
        gcongr
    _ = (Real.log (2 * b) + 1) * E := by ring

theorem ArithmeticFunction.w125812 {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      20 * b ^ 2 * Real.log (2 * b) := by
  have w055743 : 0 < b := by linarith
  have hL2 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have w667311 := Real.log_two_gt_d9
  calc _
      ≤ ∑ m ∈ range M, (Real.log (2 * b) + 1) *
          ((ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / (2 * b))) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hσ : (0 : ℝ) ≤ ArithmeticFunction.sigma 1 m := Nat.cast_nonneg _
        calc _
            = (ArithmeticFunction.sigma 1 m : ℝ) *
                (Real.log (2 * m) * Real.exp (-(m : ℝ) / b)) := by
              ring
          _ ≤ (ArithmeticFunction.sigma 1 m : ℝ) *
              ((Real.log (2 * b) + 1) * Real.exp (-(m : ℝ) / (2 * b))) :=
              mul_le_mul_of_nonneg_left (w379681 hb m) hσ
          _ = _ := by ring
    _ = (Real.log (2 * b) + 1) *
          ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.exp (-(m : ℝ) / (2 * b)) := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log (2 * b) + 1) * (2 * (2 * b) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (ArithmeticFunction.w856036 (by positivity) M) (by linarith)
    _ ≤ 20 * b ^ 2 * Real.log (2 * b) := by
        nlinarith [mul_nonneg (sq_nonneg b) (by linarith : (0 : ℝ) ≤ 12 * Real.log (2 * b) - 8)]

theorem ArithmeticFunction.w901923 {b : ℝ} (hb : 0 < b)
    (M : ℕ) :
    ∑ m ∈ range M, (ArithmeticFunction.sigma 1 m : ℝ) * Real.log (2 * m) * Real.exp (-(m : ℝ) / b) ≤
      20 * max b 1 ^ 2 * Real.log (2 * max b 1) := by
  have hB : 1 ≤ max b 1 := le_max_right _ _
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (ArithmeticFunction.w125812 hB M)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have w463900 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  have w354342 : Real.exp (-(m : ℝ) / b) ≤ Real.exp (-(m : ℝ) / max b 1) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hb (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left w354342 (by positivity)
