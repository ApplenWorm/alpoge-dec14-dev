module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace MvPolynomial.IsHomogeneous

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem v526583 {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (c : S)
    (y : σ → S) :
    MvPolynomial.aeval (fun i => c * y i) P = c ^ n * MvPolynomial.aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hs)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

end MvPolynomial.IsHomogeneous
