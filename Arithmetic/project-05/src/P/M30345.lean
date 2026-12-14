module
public import P.M81849

@[expose] public section

namespace w439130.w409989

open w351061 w387988

namespace w009739

theorem w760559 (S : Finset ℕ) (k : ℕ) :
    w723038 S k = ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p := by
  unfold w723038
  symm
  apply Finset.prod_subset
  · intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp hnot
    have hk : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization, Nat.mem_primeFactors]
      exact fun h => hnot ⟨h, hp.1⟩
    simp [hk]

end w009739

open w009739 in
theorem w622231 : w009739 := by
  intro S k hk
  set P := fun p : ℕ => p ∈ S
  have w062432 : w856042 k = (∏ p ∈ k.primeFactors with P p, p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hk' : k = (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_factorization_pow_eq_self hk.ne').symm
  have hsub : ∏ p ∈ k.primeFactors with P p, p ≤ ∏ p ∈ S with p.Prime, p := by
    apply Nat.le_of_dvd
    · exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.2, hp.1.1⟩
  have w462571 : ∏ p ∈ k.primeFactors with ¬ P p, p ≤
      ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by
    apply Finset.prod_le_prod
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    apply Nat.le_self_pow
    rw [← Nat.support_factorization] at hp'
    exact Finsupp.mem_support_iff.1 hp'
  rw [w760559, w062432]
  conv_rhs => rw [hk']
  calc (∏ p ∈ k.primeFactors with P p, p) * (∏ p ∈ k.primeFactors with ¬ P p, p) *
        ∏ p ∈ k.primeFactors with p ∈ S, p ^ k.factorization p
      = (∏ p ∈ k.primeFactors with P p, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p := by ring
    _ ≤ (∏ p ∈ S with p.Prime, p) *
        (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) *
        ∏ p ∈ k.primeFactors with ¬ P p, p ^ k.factorization p := by gcongr
    _ = _ := by ring

end w439130.w409989
