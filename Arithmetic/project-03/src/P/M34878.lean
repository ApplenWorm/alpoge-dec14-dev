import P.M00430

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

theorem w105467 : w748663 := by
  intro K _ _ n hn
  classical
  set I : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)} with hI
  have hn' : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hI0 : I ≠ 0 := by
    rw [hI, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hn'
  have hfin := Ideal.finite_factors hI0
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro w hw hmem
    apply hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le, hI,
      Ideal.span_singleton_le_iff_mem]
    exact hmem
  · have hdvd : ∏ w ∈ hfin.toFinset, w.asIdeal ∣ I := by
      apply Finset.prod_dvd_of_coprime
      · intro v _ w _ hvw
        exact Ideal.isCoprime_iff_sup_eq.mpr
          (v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)))
      · intro w hw
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
        exact hw
    have hnorm : Ideal.absNorm I = n ^ finrank ℚ K := by
      rw [hI, Ideal.absNorm_span_singleton]
      have h : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
      rw [h, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
      simp
    have hle : ∏ w ∈ hfin.toFinset, Ideal.absNorm w.asIdeal ≤ n ^ finrank ℚ K := by
      rw [← map_prod, ← hnorm]
      refine Nat.le_of_dvd ?_ (map_dvd Ideal.absNorm hdvd)
      rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hI0
    have hpos : ∀ w ∈ hfin.toFinset, (0 : ℝ) < Ideal.absNorm w.asIdeal := by
      intro w _
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
    rw [← Real.log_prod (fun w hw => (hpos w hw).ne'), ← Real.log_pow]
    apply Real.log_le_log (Finset.prod_pos hpos)
    exact_mod_cast hle

end w439130.w611278.w732448
