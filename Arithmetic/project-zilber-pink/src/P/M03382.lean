import Mathlib
import P.M08264

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem w633030 {p : ℕ} (hp : p.Prime) (w237598 : ¬ p ∣ N) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard * orderOf (p : ZMod N) =
      N.totient := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  have w758983 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K w237598,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K w237598, one_mul,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K,
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))]
    at w758983
  rw [← w758983]
  congr 1
  have w271331 : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast : algebraMap ℤ (𝓞 K) (p : ℤ) = (p : 𝓞 K) := by simp
  refine Set.ncard_congr (fun v _ => v.asIdeal) ?_ ?_ ?_
  · intro v w573381
    refine ⟨v.isPrime, ⟨?_⟩⟩
    refine w271331.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) v.asIdeal
    rw [Ideal.mem_comap, hcast]
    exact w573381
  · intro v w _ _ h
    exact HeightOneSpectrum.ext h
  · intro P hP
    obtain ⟨hP1, hP2⟩ := hP
    have hmem : (p : 𝓞 K) ∈ P := by
      rw [← hcast, ← Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    refine ⟨⟨P, hP1, ?_⟩, hmem, rfl⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    exact hp0 hmem

end w052580

end v648205
