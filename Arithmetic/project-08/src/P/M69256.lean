module

public import P.M09017

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField Polynomial

private lemma w069520 {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ Q : HeightOneSpectrum (𝓞 K), ∀ a : F,
      (1 < w.valuation F a → 1 < Q.valuation K (algebraMap F K a)) ∧
      (w.valuation F a = 1 → Q.valuation K (algebraMap F K a) = 1) := by
  have := w.isMaximal
  obtain ⟨Q, w544475, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) w.asIdeal
  let Q' : HeightOneSpectrum (𝓞 K) :=
    ⟨Q, w544475.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : Q'.asIdeal.LiesOver w.asIdeal := hQ
  have : Q'.asIdeal.IsPrime := Q'.isPrime
  have he : w.asIdeal.ramificationIdx' Q'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q'.asIdeal w.ne_bot
  refine ⟨Q', fun a => ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver (K := F) K w Q' a]
  exact ⟨fun h1 => one_lt_pow₀ h1 he, fun h1 => by rw [h1, one_pow]⟩

private lemma w953807 {K : Type} [Field K] [NumberField K]
    (Q : HeightOneSpectrum (𝓞 K)) (x : K) :
    1 < HeightOneSpectrum.adicAbv K Q x ↔ 1 < Q.valuation K x := by
  rw [HeightOneSpectrum.adicAbv_def, NNReal.one_lt_coe,
    ← (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal Q)).lt_iff_lt,
    map_one]

private lemma w939714 {K : Type} [Field K] [NumberField K]
    (Q : HeightOneSpectrum (𝓞 K)) (x : K) :
    HeightOneSpectrum.adicAbv K Q x = 1 ↔ Q.valuation K x = 1 := by
  rw [HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (HeightOneSpectrum.one_lt_absNorm_nnreal Q).ne']

theorem w786762 : w237273 := by
  intro F _ _ φ w M hM
  let : Algebra F ℂ := φ.toAlgebra
  have hp : (X ^ M - C 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero (by omega) 1
  have hint : ∀ z ∈ (X ^ M - C 1 : F[X]).rootSet ℂ, IsIntegral F z := fun z hz =>
    ⟨X ^ M - C 1, monic_X_pow_sub_C 1 (by omega), (mem_rootSet.1 hz).2⟩
  set E : IntermediateField F ℂ := IntermediateField.adjoin F ((X ^ M - C 1 : F[X]).rootSet ℂ)
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  have : FiniteDimensional ℚ E := Module.Finite.trans F E
  have : NumberField E := ⟨⟩
  obtain ⟨Q, hQ⟩ := w069520 (K := E) w
  refine ⟨E.toSubfield, HeightOneSpectrum.adicAbv E Q,
    HeightOneSpectrum.isNonarchimedean_adicAbv E Q, fun a => E.algebraMap_mem a, ?_, ?_, ?_⟩
  · intro z hz
    refine IntermediateField.subset_adjoin F _ (mem_rootSet.2 ⟨hp, ?_⟩)
    simp [hz]
  · intro b hb
    have hb' : IsIntegral ℤ (b : E) :=
      (isIntegral_algHom_iff (E.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 hb
    exact Q.adicAbv_coe_le_one (K := E) (HeightOneSpectrum.one_lt_absNorm_nnreal Q) ⟨b, hb'⟩
  · intro a b hab
    have hb : (b : E) = algebraMap F E a := Subtype.ext hab
    obtain ⟨h1, h2⟩ := hQ a
    change (_ → 1 < HeightOneSpectrum.adicAbv E Q (b : E)) ∧
      (_ → HeightOneSpectrum.adicAbv E Q (b : E) = 1)
    rw [hb, w953807, w939714]
    exact ⟨h1, h2⟩

end w387988
