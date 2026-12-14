module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace w387988

open scoped NNReal

theorem w382780 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (p : Polynomial K) (r : ℝ≥0) (y : K) (hp : p.Monic)
    (hc : ∀ i < p.natDegree, v (p.coeff i) ≤ r ^ (p.natDegree - i)) (hy : p.eval y = 0) :
    v y ≤ r := by
  by_contra hle
  have hlt : r < v y := not_le.mp hle
  have hy0 : v y ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hsum : p.eval y = (∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i) + y ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have w800715 : v (∑ i ∈ Finset.range p.natDegree, p.coeff i * y ^ i) < v (y ^ p.natDegree) := by
    refine v.map_sum_lt (by simpa using pow_ne_zero _ hy0) fun i hi => ?_
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have hk : p.natDegree - i ≠ 0 := Nat.sub_ne_zero_of_lt hi'
    calc v (p.coeff i * y ^ i) = v (p.coeff i) * v y ^ i := by rw [map_mul, map_pow]
      _ ≤ r ^ (p.natDegree - i) * v y ^ i := by gcongr; exact hc i hi'
      _ < v y ^ (p.natDegree - i) * v y ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le hk) (pow_pos (pos_iff_ne_zero.mpr hy0) _)
      _ = v (y ^ p.natDegree) := by rw [← pow_add, Nat.sub_add_cancel hi'.le, map_pow]
  have heq : v (p.eval y) = v (y ^ p.natDegree) := by
    rw [hsum]; exact Valuation.map_add_eq_of_lt_right v w800715
  rw [hy, map_zero, map_pow] at heq
  exact pow_ne_zero _ hy0 heq.symm

end w387988
