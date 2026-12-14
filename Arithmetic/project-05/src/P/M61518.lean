module
public import P.M60889

@[expose] public section

namespace w439130.w409989

open w351061 w387988

namespace w876946

theorem w567850 {q : ℕ} (hq : Squarefree q) {s : Finset ℕ} (hs : q.primeFactors ⊆ s) :
    q = ∏ p ∈ s with p ∈ q.primeFactors, p := by
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
  exact (Nat.prod_primeFactors_of_squarefree hq).symm

end w876946

open w876946 in
theorem w626037 : w876946 := by
  intro M q hM hq hdvd
  have w780477 : q ∣ M := (Dvd.intro_left _ (sq q).symm).trans hdvd
  have hq' := w567850 hq (Nat.primeFactors_mono w780477 hM.ne')
  have w062432 : w856042 M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hM' : M = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p) *
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  have w660186 : ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2 ≤
      ∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hpq : p ∈ q.primeFactors := (Finset.mem_filter.1 hp).2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    apply Nat.pow_le_pow_right hp.pos
    rw [← hp.pow_dvd_iff_le_factorization hM.ne']
    exact (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hpq) 2).trans hdvd
  have hout : ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ≤
      ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p ^ M.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  calc q * w856042 M
      = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
        ((∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p) *
          ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p) := by
        rw [w062432]
        exact congrArg (· * _) hq'
    _ = (∏ p ∈ M.primeFactors with p ∈ q.primeFactors, p ^ 2) *
        ∏ p ∈ M.primeFactors with p ∉ q.primeFactors, p := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        simp only [sq]
    _ ≤ _ := Nat.mul_le_mul w660186 hout
    _ = M := hM'.symm

end w439130.w409989
