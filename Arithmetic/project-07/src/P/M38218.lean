module
public import P.M25666
public import P.M33446
public import P.M71568
public import P.M58173
public import P.M55611

@[expose] public section

namespace w387988

open scoped NNReal

theorem w843000 : w210971 := by
  intro K _ v μ₀ e x₀ x Q y he hQ hx hint w795580 hy
  set r : ℝ≥0 := ⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k) with w125413
  have hr1 : r ≤ 1 := w322976 e _ fun k =>
    (v.map_sub (x k) (x₀ k)).trans (max_le (hx k).2 (hx k).1)
  have ht : ∀ k, v ((x - x₀) k) ≤ r ^ e k := fun k =>
    show v (x k - x₀ k) ≤ r ^ e k from w788690 e he (fun j => v (x j - x₀ j)) k
  have w527694 : (Q.map (MvPolynomial.eval x)).Monic := hQ.map _
  have w237745 : (Q.map (MvPolynomial.eval x)).natDegree = Q.natDegree := hQ.natDegree_map _
  refine w382780 v _ (r ^ μ₀) y w527694 (fun i hi => ?_) hy
  rw [Polynomial.coeff_map, w237745, ← pow_mul]
  have w800729 := w532120 x₀ (x - x₀) (Q.coeff i)
  rw [sub_add_cancel] at w800729
  rw [← w800729]
  refine w781457 v e _ r (x - x₀) _ hr1 ht (hint i) ?_
  intro m hm
  rw [mul_comm]
  exact w795580 i m hm

end w387988
