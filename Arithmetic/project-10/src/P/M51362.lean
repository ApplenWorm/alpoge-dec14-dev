module

public import P.M22064

@[expose] public section

namespace w387988.w007212

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def w561608 (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma w618050 (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    w561608 g n = n.factorization.prod g := by
  simp [w561608, hn]

private lemma w501309 (g : ℕ → ℕ → R) :
    (w561608 g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [w618050], ?_⟩
  intro m n hm hn hmn
  rw [w618050 g (mul_ne_zero hm hn), w618050 g hm,
    w618050 g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem w222886 : w505822 := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (w501309 g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * w561608 g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (w618050 g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end w387988.w007212
