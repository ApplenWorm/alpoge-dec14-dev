import P.M08416

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w723718

theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] (σ : A →+* B) (x : ι → A) (f : MvPolynomial ι ℤ) :
    σ (aeval x f) = aeval (fun l => σ (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w191217 {ι A : Type} [CommRing A] (w : ι → ℕ) (u : A) (x : ι → A) (f : MvPolynomial ι ℤ) (D : ℕ)
    (hf : f.IsWeightedHomogeneous w D) : aeval (fun l => u ^ w l * x l) f = u ^ D * aeval x f := by
  have key : ∀ a : ι →₀ ℕ, (a.prod fun n e => (u ^ w n * x n) ^ e) =
      u ^ (Finsupp.weight w a) * a.prod fun n e => x n ^ e := by
    intro a
    simp only [mul_pow, Finsupp.prod_mul, ← pow_mul]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_monomial, aeval_monomial, key, hf (mem_support_iff.mp ha)]
  ring

theorem w949705 {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit ((q : ℕ) : WittVector p K) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h : ((q : ℕ) : WittVector p K).coeff 0 = (q : K) := by
    exact map_natCast (WittVector.constantCoeff (p := p) (R := K)) q
  rw [h]
  intro h0
  rw [CharP.cast_eq_zero_iff K p] at h0
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h0)

end w723718
end w439130.Flat
