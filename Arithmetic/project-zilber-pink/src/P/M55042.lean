module

public import P.M11189

@[expose] public section

namespace w439130.w611278.v276569

open IsLocalRing Module.associatedPrimes

variable {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime]

private theorem w544570 (a : A) :
    (Ideal.span {a}).localized' (Localization.AtPrime P) P.primeCompl
      (Algebra.linearMap A (Localization.AtPrime P)) =
      Ideal.span {algebraMap A (Localization.AtPrime P) a} := by
  rw [Ideal.span, Submodule.localized'_span, Set.image_singleton]
  rfl

private theorem w307896 (a : A)
    (hP : P ∈ associatedPrimes A (A ⧸ Ideal.span {a})) :
    maximalIdeal (Localization.AtPrime P) ∈ associatedPrimes (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ Ideal.span {algebraMap A (Localization.AtPrime P) a}) := by
  rw [← w544570]
  exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
    P.primeCompl ((Ideal.span {a}).toLocalizedQuotient' (Localization.AtPrime P) P.primeCompl
      (Algebra.linearMap A (Localization.AtPrime P))) _
    (by simpa [Localization.AtPrime.under_maximalIdeal] using hP)

theorem w916656 : w200825 := by
  intro hloc A _ _ _ _ a P ha hP
  have := hP.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors
  have ha' : algebraMap A (Localization.AtPrime P) a ≠ 0 :=
    (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors).ne_iff' (map_zero _) |>.mpr ha
  have w300189 := hloc _ _ ha' (w307896 P a hP)
  have w745873 : a ∈ P := by
    have := hP.annihilator_le
    rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at this
    exact this (Ideal.subset_span rfl)
  refine le_antisymm ?_ ?_
  · have hle : (maximalIdeal (Localization.AtPrime P)).height ≤ 1 := by
      rw [← (maximalIdeal _).span_singleton_generator]
      refine Ideal.height_span_singleton_le_one fun hu ↦ ?_
      exact (mem_maximalIdeal _).mp (Submodule.IsPrincipal.generator_mem _) hu
    rwa [← IsLocalization.height_under P.primeCompl,
      Localization.AtPrime.under_maximalIdeal] at hle
  · calc 1 ≤ (Ideal.span {a}).height :=
          Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero ha)
      _ ≤ P.height := Ideal.height_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr w745873))

end w439130.w611278.v276569
