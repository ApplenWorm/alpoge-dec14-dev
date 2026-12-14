import Mathlib
import P.M33870
import P.M96595
import P.M51919

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem w381576 {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R F x)) =
      (multiplicity v.asIdeal (Ideal.span {x}) : ℤ) := by
  have w513829 : Ideal.span {x} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F v w513829,
    Ideal.count_associates_factors_eq w513829 v.isPrime v.ne_bot,
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity w513829 v]

private theorem w646131 {R F : Type} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) {n d : R} (hn : n ≠ 0)
    (hd : d ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors R)
      (algebraMap R F n / algebraMap R F d)) =
      (multiplicity v.asIdeal (Ideal.span {n}) : ℤ) - (multiplicity v.asIdeal (Ideal.span {d}) : ℤ) := by
  have hn' : algebraMap R F n ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hn
  have hd' : algebraMap R F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hn')
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero hd')),
    ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
    w381576 v hn, w381576 v hd, sub_eq_add_neg]

theorem w603519 (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal.under (𝓞 K) = p.asIdeal) (hp : ¬ w988379 K M p.asIdeal) (t : K) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (algebraMap K M t)) =
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) t) := by
  have hlo : w.asIdeal.LiesOver p.asIdeal := ⟨hw.symm⟩
  have hI : w.asIdeal.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hp ⟨w.asIdeal, w.isMaximal, hw, h⟩
  have he : p.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal w.asIdeal p.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(M/K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K)) p.asIdeal w.asIdeal, hI]
    exact Subgroup.card_bot
  have hmul : ∀ x : 𝓞 K, x ≠ 0 →
      multiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 M) x}) =
        multiplicity p.asIdeal (Ideal.span {x}) := by
    intro x hx
    have hx' : Ideal.span {x} ≠ ⊥ := by simpa using hx
    refine multiplicity_eq_of_emultiplicity_eq_some ?_
    rw [← Set.image_singleton, ← Ideal.map_span,
      Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hx' p.irreducible w.irreducible w.ne_bot, he,
      Nat.cast_one, one_mul, (FiniteMultiplicity.of_prime_left p.prime hx').emultiplicity_eq_multiplicity]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) t
  have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have w143865 : n ≠ 0 := by
    rintro rfl
    simp at ht
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M n, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M d,
    w646131 w ((map_ne_zero_iff _ hinj).2 w143865) ((map_ne_zero_iff _ hinj).2 w579870),
    w646131 p w143865 w579870, hmul n w143865, hmul d w579870]

end v502187

end w836705

end w507089

end v648205
