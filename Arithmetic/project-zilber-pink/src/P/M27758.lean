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

omit [NumberField K] [IsGalois K M] in
private lemma w076450 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ))
    (x : 𝓞 M) (hx : x ≠ 0) :
    multiplicity w.asIdeal (Ideal.span {x}) =
      multiplicity v.asIdeal (Ideal.span {σ • x}) := by
  have hsx : σ • x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg (fun y => σ⁻¹ • y) h
  have h1 : Ideal.span {x} ≠ ⊥ := by simpa using hx
  have h2 : Ideal.span {σ • x} ≠ ⊥ := by simpa using hsx
  have hf1 : FiniteMultiplicity w.asIdeal (Ideal.span {x}) :=
    FiniteMultiplicity.of_prime_left w.prime h1
  have hf2 : FiniteMultiplicity v.asIdeal (Ideal.span {σ • x}) :=
    FiniteMultiplicity.of_prime_left v.prime h2
  have key : emultiplicity w.asIdeal (Ideal.span {x}) =
      emultiplicity v.asIdeal (Ideal.span {σ • x}) := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, hvw]
    let e : 𝓞 M ≃+* 𝓞 M := MulSemiringAction.toRingEquiv Gal(M/K) (𝓞 M) σ
    have hc : v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ) =
        v.asIdeal.comap e := rfl
    rw [hc, ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm]
    rfl
  rw [hf1.emultiplicity_eq_multiplicity, hf2.emultiplicity_eq_multiplicity] at key
  exact_mod_cast key

omit [NumberField K] [IsGalois K M] in
private lemma w670166 (u : HeightOneSpectrum (𝓞 M)) (r : 𝓞 M) (hr : r ≠ 0) :
    ((Associates.mk u.asIdeal).count (Associates.mk (Ideal.span {r} : Ideal (𝓞 M))).factors : ℤ) =
      (multiplicity u.asIdeal (Ideal.span {r}) : ℤ) := by
  have h := u.intValuation_if_neg hr
  rw [u.intValuation_eq_exp_neg_multiplicity hr, WithZero.exp_inj, neg_inj] at h
  exact h.symm

omit [NumberField K] [IsGalois K M] in
private lemma w071768 (p q : 𝓞 M) :
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        (algebraMap (𝓞 M) M p / algebraMap (𝓞 M) M q) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) ((algebraMap (𝓞 M) M q)⁻¹) *
        ((Ideal.span {p} : Ideal (𝓞 M)) : FractionalIdeal (nonZeroDivisors (𝓞 M)) M) := by
  rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
    div_eq_inv_mul]

theorem w384225 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hvw : w.asIdeal = v.asIdeal.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) σ)) (a : M) :
    FractionalIdeal.count M w (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) a) =
      FractionalIdeal.count M v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (σ a)) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 M) a
  have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have w143865 : n ≠ 0 := by
    rintro rfl
    simp at ha
  have hσ : ∀ y : 𝓞 M, σ (algebraMap (𝓞 M) M y) = algebraMap (𝓞 M) M (σ • y) := fun y => rfl
  have w713276 : ∀ y : 𝓞 M, y ≠ 0 → σ • y ≠ 0 := by
    intro y hy h
    apply hy
    simpa using congrArg (fun z => σ⁻¹ • z) h
  have w361782 := w713276 d w579870
  have hsn := w713276 n w143865
  have hI1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M n / algebraMap (𝓞 M) M d) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha
  have hI2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
      (algebraMap (𝓞 M) M (σ • n) / algebraMap (𝓞 M) M (σ • d)) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    refine div_ne_zero ?_ ?_
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr hsn
    · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 M) M)).mpr w361782
  rw [map_div₀, hσ, hσ]
  rw [FractionalIdeal.count_well_defined (K := M) (v := w) hI1 (w071768 n d),
    FractionalIdeal.count_well_defined (K := M) (v := v) hI2
      (w071768 (σ • n) (σ • d)),
    w670166 w n w143865, w670166 w d w579870,
    w670166 v _ hsn, w670166 v _ w361782,
    w076450 σ v w hvw n w143865, w076450 σ v w hvw d w579870]

theorem w264560 (Q Q' : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (h : Q.under (𝓞 K) = Q'.under (𝓞 K)) :
    ∃ τ : Gal(M/K), Q' = Q.comap (MulSemiringAction.toRingHom Gal(M/K) (𝓞 M) τ) := by
  classical
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have hQp : Q.IsPrime := hQ.isPrime
  have w312901 : Q'.IsPrime := hQ'.isPrime
  have h1 : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  have h2 : Q'.LiesOver (Q.under (𝓞 K)) := ⟨h⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 K)) Q Q' Gal(M/K)
  refine ⟨τ⁻¹, ?_⟩
  open scoped Pointwise in
  rw [← hτ, Ideal.pointwise_smul_eq_comap]
  rfl

end v502187

end w836705

end w507089

end v648205
