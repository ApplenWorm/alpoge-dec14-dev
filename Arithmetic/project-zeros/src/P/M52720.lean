import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w208118 (n : ℕ) (hn : n ≠ 0) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal)
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) :
    ∏ p ∈ S, Ideal.absNorm p ^ w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p =
      n ^ Module.finrank ℚ K := by
  classical
  set N : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)} with hN
  have w595136 : N ≠ ⊥ := by
    rw [hN, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hnorm : Ideal.absNorm N = n ^ Module.finrank ℚ K := by
    rw [hN, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have w728137 : (UniqueFactorizationMonoid.normalizedFactors N).prod = N :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors w595136)
  have h1 : Ideal.absNorm N = ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors N).toFinset,
      Ideal.absNorm p ^ (UniqueFactorizationMonoid.normalizedFactors N).count p := by
    conv_lhs => rw [← w728137]
    rw [map_multiset_prod, Finset.prod_multiset_map_count]
  rw [← hnorm, h1]
  simp only [w507089.w836705.v490912]
  symm
  apply Finset.prod_subset
  · intro p hp
    rw [Multiset.mem_toFinset] at hp
    have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
    have hp0 : p ≠ ⊥ := hpr.ne_zero
    have hmax : p.IsMaximal :=
      (Ideal.isPrime_of_prime hpr).isMaximal hp0
    apply hnS p hmax
    have hdvd : p ∣ N := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
    exact Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self _)
  · intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    simp [w507089.w836705.v490912, Multiset.count_eq_zero.mpr hp]

end

end v648205.w538264.w107924
