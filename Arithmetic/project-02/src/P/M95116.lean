import P.M53953
import P.M67842

noncomputable section

namespace w439130.v917244
namespace w003485

open MvPolynomial Matrix w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653

theorem w936188 {σ K : Type} [Fintype σ] [Field K] [CharZero K] (D : Derivation ℚ K K) (t : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval t P) = ∑ i, aeval t (pderiv i P) * D (t i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval t (pderiv j (p * X i)) =
        aeval t p * (if j = i then 1 else 0) + t i * aeval t (pderiv j p) := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : j = i
      · subst hij
        simp [mul_comm]
      · simp [Pi.single_apply, hij, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]


end w003485
end w439130.v917244
