module

public import P.M82919

@[expose] public section

namespace w920300.v335278.w334899.w652623


open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w655109 : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
  intro x
  refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
  rw [← RingHom.ext_int ((Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) : ℤ →+* 𝓞 ℚ)
    (algebraMap ℤ (𝓞 ℚ)), RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]

theorem w841316 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ)) =
      Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} := by
  have he : ((Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) : ℤ →+* 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) :=
    RingHom.ext_int _ _
  have w428092 : v.asIdeal = (v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))).map
      ((Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) : ℤ →+* 𝓞 ℚ) := by
    rw [he, Ideal.map_comap_of_surjective _ w655109]
  have hcard : Ideal.absNorm (v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))) =
      Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv.symm w428092).toEquiv
  rw [← hcard, Int.ideal_span_absNorm_eq_self]

theorem w797578 (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal (𝓞 M)) :
    (Q.IsPrime ∧ Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = v.asIdeal) ↔
      Q ∈ (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 M) := by
  have hcomp : Q.under ℤ =
      (Q.comap (algebraMap (𝓞 ℚ) (𝓞 M))).comap (algebraMap ℤ (𝓞 ℚ)) := by
    change Q.comap (algebraMap ℤ (𝓞 M)) = _
    rw [Ideal.comap_comap, RingHom.ext_int (algebraMap ℤ (𝓞 M))
      ((algebraMap (𝓞 ℚ) (𝓞 M)).comp (algebraMap ℤ (𝓞 ℚ)))]
  constructor
  · rintro ⟨hQ, w573381⟩
    refine ⟨hQ, ⟨?_⟩⟩
    rw [hcomp, w573381, w841316]
  · rintro ⟨hQ, ⟨h⟩⟩
    refine ⟨hQ, Ideal.comap_injective_of_surjective _ w655109 ?_⟩
    rw [← hcomp, w841316, ← h]

theorem v700045 {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).Finite := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hp'.ne_zero)
  exact IsDedekindDomain.primesOver_finite _ _

theorem v449516 {p : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 M)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) : Q ≠ ⊥ := by
  rintro rfl
  have h : Ideal.span {(p : ℤ)} = (⊥ : Ideal (𝓞 M)).under ℤ := hQ.2.over
  rw [Ideal.under, Ideal.comap_bot_of_injective _ (algebraMap ℤ (𝓞 M)).injective_int,
    Ideal.span_singleton_eq_bot] at h
  exact hp.ne_zero (by exact_mod_cast h)

theorem w450265 {p : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 M)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) :
    Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  rw [← hQ.2.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

theorem w038943 : Algebra.IsInvariant ℤ (𝓞 M) Gal(M/ℚ) := by
  refine ⟨fun b hb => ?_⟩
  have w779677 := ((IsGalois.tfae (F := ℚ) (E := M)).out 1 2).mp (inferInstance : IsGalois ℚ M)
  have hfix : (b : M) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(M/ℚ)) := by
    rintro ⟨g, -⟩
    exact congrArg ((↑) : 𝓞 M → M) (hb g)
  rw [w779677, IntermediateField.mem_bot] at hfix
  obtain ⟨q, hq⟩ := hfix
  have w751579 : IsIntegral ℤ q := by
    have hb' : IsIntegral ℤ (b : M) := b.2
    rw [← hq] at hb'
    exact isIntegral_algebraMap_iff.mp hb'
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp w751579
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [← hq, ← hn]
  simp

theorem w612083 {p : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 M)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) :
    ∃ σ : Gal(M/ℚ), IsArithFrobAt ℤ σ Q := by
  haveI := w038943 (M := M)
  haveI := hQ.1
  haveI : Finite (𝓞 M ⧸ Q) :=
    Ideal.finiteQuotientOfFreeOfNeBot Q (v449516 hp hQ)
  exact IsArithFrobAt.exists_of_isInvariant ℤ Gal(M/ℚ) Q

end w920300.v335278.w334899.w652623
