import Mathlib
import P.M33870
import P.M20871
import P.M58045

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace v481545

variable {K : Type*} [Field K] [NumberField K]

theorem w919143 (B : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ B}.Finite := by
  exact Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B

theorem w732175 (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p f : ℕ, p.Prime ∧ 0 < f ∧ Ideal.absNorm v.asIdeal = p ^ f := by
  classical
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have w713276 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 K ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp w713276
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨n, hp, hn⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), n, hp, n.pos, ?_⟩
  rw [← hn, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

theorem w245201 (p : ℕ) (hp : p.Prime) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∈ S, p ∣ Ideal.absNorm v.asIdeal) :
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Module.finrank ℚ K * Real.log p := by
  classical
  have hmem : ∀ v ∈ S, ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    intro v w573381
    obtain ⟨q, f, hq, hf, he⟩ := w732175 v
    have w672845 : p ∣ q ^ f := he ▸ hS v w573381
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow w672845)
    subst hpq
    have h := Ideal.absNorm_mem v.asIdeal
    rw [he, Nat.cast_pow] at h
    exact v.isPrime.mem_of_pow_mem f h
  have hdvd : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {((p : ℕ) : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v _ w _ hvw
      have := v.isMaximal
      have := w.isMaximal
      exact Ideal.isCoprime_of_isMaximal (fun h => hvw (HeightOneSpectrum.ext h))
    · intro v w573381
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hmem v w573381))
  have hN := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hN
  have hle : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℚ K :=
    Nat.le_of_dvd (pow_pos hp.pos _) hN
  have hpos : ∀ v ∈ S, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [← Real.log_prod (fun v w573381 => (hpos v w573381).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos hpos)
  exact_mod_cast hle

end v481545

end v648205
