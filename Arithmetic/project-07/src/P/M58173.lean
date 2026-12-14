module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace w387988

open scoped NNReal

theorem w781457 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (e : Fin 2 → ℕ) (D : ℕ) (r : ℝ≥0) (t : Fin 2 → K) (P : MvPolynomial (Fin 2) K) (hr : r ≤ 1)
    (ht : ∀ k, v (t k) ≤ r ^ e k) (hint : ∀ m, v (P.coeff m) ≤ 1)
    (w795580 : ∀ m, P.coeff m ≠ 0 → D ≤ e 0 * m 0 + e 1 * m 1) :
    v (MvPolynomial.eval t P) ≤ r ^ D := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [MvPolynomial.eval_eq']
  refine Valuation.map_sum_le v fun m hm => ?_
  have hm' : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [huniv, Finset.prod_pair (by decide), map_mul, map_mul, map_pow, map_pow]
  calc v (P.coeff m) * (v (t 0) ^ m 0 * v (t 1) ^ m 1)
      ≤ 1 * ((r ^ e 0) ^ m 0 * (r ^ e 1) ^ m 1) :=
        mul_le_mul' (hint m) (mul_le_mul' (pow_le_pow_left₀ zero_le (ht 0) _)
          (pow_le_pow_left₀ zero_le (ht 1) _))
    _ = r ^ (e 0 * m 0 + e 1 * m 1) := by rw [one_mul, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ r ^ D := pow_le_pow_of_le_one zero_le hr (w795580 m hm')

end w387988
