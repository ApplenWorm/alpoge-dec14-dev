module
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace w387988

open Polynomial

private theorem w569168 (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  by_cases hi : i ≤ p.natDegree
  · calc p.coeff i = p.coeff i * 1 ^ i := by simp
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * 1 ^ k :=
        Finset.single_le_sum (f := fun k => p.coeff k * 1 ^ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    exact Nat.zero_le _

private theorem w494788 (j : ℕ) :
    ∀ i, |(descPochhammer ℤ j).coeff i| ≤ ((ascPochhammer ℕ j).coeff i : ℤ) := by
  induction j with
  | zero =>
    intro i
    rcases i with _ | i <;> simp [coeff_one]
  | succ j ih =>
    intro i
    rw [descPochhammer_succ_right, ascPochhammer_succ_right, ← C_eq_natCast, ← C_eq_natCast]
    rcases i with _ | i
    · have h0 := ih 0
      simp only [mul_coeff_zero, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero, zero_sub,
        zero_add, mul_neg, abs_neg, abs_mul, Nat.abs_cast, Nat.cast_mul, Nat.cast_id]
      exact mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)
    · have h1 := ih i
      have h2 := ih (i + 1)
      rw [coeff_mul_X_sub_C, mul_add, coeff_add, coeff_mul_X, coeff_mul_C]
      push_cast
      calc |(descPochhammer ℤ j).coeff i - (descPochhammer ℤ j).coeff (i + 1) * j|
          ≤ |(descPochhammer ℤ j).coeff i| + |(descPochhammer ℤ j).coeff (i + 1) * j| :=
            abs_sub _ _
        _ = |(descPochhammer ℤ j).coeff i| + |(descPochhammer ℤ j).coeff (i + 1)| * j := by
            rw [abs_mul, Nat.abs_cast]
        _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem w699358 (j i : ℕ) : |(descPochhammer ℤ j).coeff i| ≤ (j.factorial : ℤ) := by
  calc |(descPochhammer ℤ j).coeff i| ≤ ((ascPochhammer ℕ j).coeff i : ℤ) :=
        w494788 j i
    _ ≤ (((ascPochhammer ℕ j).eval 1 : ℕ) : ℤ) := by exact_mod_cast w569168 _ i
    _ = (j.factorial : ℤ) := by rw [ascPochhammer_eval_one, Nat.cast_id]

end w387988
