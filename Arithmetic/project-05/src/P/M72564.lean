module
public import P.M73293

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Module

private theorem w702930 {F : Type} [Field F] [NumberField F] (n : ℤ)
    (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)}) :
    ∏ v ∈ s, Ideal.absNorm v.asIdeal ∣ n.natAbs ^ finrank ℚ F := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) hs
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal fun h => hvw (HeightOneSpectrum.ext h))
  have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rwa [map_prod, Ideal.absNorm_span_singleton, ← map_intCast (algebraMap ℤ (𝓞 F)),
    Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at h

theorem w850839 : w084389 := by
  intro F _ _ n hn
  have w477261 : Ideal.span {(n : 𝓞 F)} ≠ 0 := by simpa using hn
  have hfin := Ideal.finite_factors w477261
  have w181343 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1} =
      {v | v.asIdeal ∣ Ideal.span {(n : 𝓞 F)}} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← HeightOneSpectrum.valuation_lt_one_iff_dvd (K := F),
      map_intCast]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have w713276 : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v =>
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1},
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ _
  rw [w181343, finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_iff₀' hd,
    ← Real.log_prod fun v _ => w713276 v, ← Real.log_pow]
  refine Real.log_le_log (Finset.prod_pos fun v _ => (w713276 v).symm.lt_of_le (Nat.cast_nonneg _)) ?_
  have h := Nat.le_of_dvd (by positivity) (w702930 n hfin.toFinset
    fun v w573381 => hfin.mem_toFinset.mp w573381)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_prod, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

end w387988
