import P.M12134

noncomputable section

namespace w439130.w893729.w133511

open Algebra w285463 IntermediateField nonZeroDivisors

theorem up (R : Type) {B : Type} (S T : Type) [CommRing R] [CommRing B] [CommRing S] [CommRing T] [Algebra R B]
    [Algebra B S] [Algebra B T] [Algebra R S] [Algebra R T] [IsScalarTower R B S] [IsScalarTower R B T]
    {N N' : Submonoid B} [IsLocalization N S] [IsLocalization N' T] (h : N ≤ N') [FormallySmooth R S] :
    FormallySmooth R T := by
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe S T N N' h
  have := IsLocalization.localization_isScalarTower_of_submonoid_le S T N N' h
  have := IsLocalization.isLocalization_of_submonoid_le S T N N' h
  have : IsScalarTower R S T := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R B S, ← IsScalarTower.algebraMap_apply B S T, ← IsScalarTower.algebraMap_apply]
  have := FormallySmooth.of_isLocalization (R := S) (Rₘ := T) (N'.map (algebraMap B S))
  exact FormallySmooth.comp R S T

theorem w946033 (R B S : Type) [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra B S] [Algebra R S]
    [IsScalarTower R B S] [FinitePresentation R B] (M : Submonoid R) [IsLocalization (algebraMapSubmonoid B M) S]
    [FormallySmooth R S] : ∃ c ∈ M, FormallySmooth R (Localization.Away (algebraMap R B c)) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 (isOpen_smoothLocus (R := R) (A := B)).isClosed_compl
  obtain ⟨_, h, c, hc, rfl⟩ : ∃ x ∈ (I : Set B), x ∈ (algebraMapSubmonoid B M : Set B) :=
    Set.not_disjoint_iff.1 (fun d => by
      obtain ⟨p, hp, h1, h2⟩ := I.exists_le_prime_disjoint _ d
      have : (⟨p, hp⟩ : PrimeSpectrum B) ∈ (smoothLocus R B)ᶜ := hI ▸ h1
      exact this (up R S (Localization.AtPrime p) (N := algebraMapSubmonoid B M) (N' := p.primeCompl)
        fun x hx => Set.disjoint_right.1 h2 hx))
  refine ⟨c, hc, basicOpen_subset_smoothLocus_iff.1 fun p hp => by_contra fun n => hp ?_⟩
  exact (hI ▸ n : p ∈ PrimeSpectrum.zeroLocus (I : Set B)) h

section

variable (R R' : Type) {K : Type} [CommRing R] [CommRing R'] [Field K] [Algebra R R'] [Algebra R K] [Algebra R' K]
  [IsScalarTower R R' K] (ψ : K)

abbrev v926054 {A : Subalgebra R K} {A' : Subalgebra R' K} (h : ∀ z ∈ A, z ∈ A') : Algebra A A' :=
  (A.val.toRingHom.codRestrict A' fun z => h z z.2).toAlgebra

theorem w071617 {A : Subalgebra R K} {A' : Subalgebra R' K} (h : ∀ z ∈ A, z ∈ A') : letI := v926054 R R' h
    IsScalarTower A A' K ∧ IsScalarTower R A A' ∧ ∀ a, (algebraMap A A' a : K) = a :=
  letI := v926054 R R' h
  ⟨.of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun _ => rfl, fun _ => rfl⟩

theorem small : ∀ z ∈ Algebra.adjoin R {ψ}, z ∈ Algebra.adjoin R' {ψ} := fun _ hz =>
  (Subalgebra.mem_restrictScalars R).1 (Algebra.adjoin_le (fun _ h => (Subalgebra.mem_restrictScalars R).2
    (Algebra.subset_adjoin h)) hz)

theorem v509008 (z : K) : z ∈ v911682 R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) z :=
  (Subalgebra.mem_restrictScalars R).trans (mem_integralClosure_iff _ _)

theorem le : ∀ z ∈ v911682 R ψ, z ∈ v911682 R' ψ := fun z hz => by
  let _ := v926054 R R' (small R R' ψ)
  have := (w071617 R R' (small R R' ψ)).1
  exact (v509008 R' ψ z).2 ((v509008 R ψ z).1 hz).tower_top

theorem v121055 (M : Submonoid R) [IsLocalization M R'] (A : Subalgebra R K) (A' : Subalgebra R' K) [Algebra A A']
    (e : ∀ a, (algebraMap A A' a : K) = a) (h : ∀ z ∈ A', ∃ m : M, m • z ∈ A) :
    IsLocalization (algebraMapSubmonoid A M) A' := by
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {x y} c => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    convert (IsLocalization.map_units R' ⟨m, hm⟩).map (algebraMap R' A') using 1
    exact Subtype.ext ((e _).trans (IsScalarTower.algebraMap_apply R R' K m))
  · obtain ⟨m, hm⟩ := h z z.2
    refine ⟨⟨⟨_, hm⟩, _, m, m.2, rfl⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, e, e, mul_comm]
    exact (Algebra.smul_def (m : R) (z : K)).symm
  · rw [show x = y from Subtype.ext (by rw [← e, c, e])]

theorem v807956 (M : Submonoid R) [IsLocalization M R'] : letI := v926054 R R' (le R R' ψ)
    IsLocalization (algebraMapSubmonoid (v911682 R ψ) M) (v911682 R' ψ) := by
  let _ := v926054 R R' (le R R' ψ)
  refine v121055 R R' M _ _ (w071617 R R' (le R R' ψ)).2.2 fun z hz => ?_
  let _ := v926054 R R' (small R R' ψ)
  have := (w071617 R R' (small R R' ψ)).1
  have := v121055 R R' M _ _ (w071617 R R' (small R R' ψ)).2.2 fun z hz =>
    multiple_mem_adjoin_of_mem_localization_adjoin M R' _ z hz
  obtain ⟨⟨_, m, hm, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (algebraMapSubmonoid (Algebra.adjoin R {ψ}) M) z ((v509008 R' ψ z).1 hz)
  rw [Submonoid.smul_def, algebraMap_smul] at h
  exact ⟨⟨m, hm⟩, (v509008 R ψ _).2 h⟩

end

section

variable (R F : Type) {K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field F]
  [CharZero F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K] {ψ : K}
  (hψ : Transcendental F ψ) [FiniteDimensional F⟮ψ⟯ K]
include hψ

theorem v327114 : Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K) := by
  let A := Algebra.adjoin R {ψ}
  let e := Polynomial.algEquivOfTranscendental R ψ (hψ.restrictScalars (IsFractionRing.injective R F))
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  let _ : Algebra A F⟮ψ⟯ := (Subalgebra.inclusion (T := F⟮ψ⟯.toSubalgebra.restrictScalars R)
    (Algebra.adjoin_le (IntermediateField.subset_adjoin F _))).toRingHom.toAlgebra
  have : IsScalarTower A F⟮ψ⟯ K := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A F⟮ψ⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective _)
  have : IsFractionRing A F⟮ψ⟯ := .of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    obtain ⟨m, hm⟩ := multiple_mem_adjoin_of_mem_localization_adjoin R⁰ F _ r hr
    obtain ⟨n, hn⟩ := multiple_mem_adjoin_of_mem_localization_adjoin R⁰ F _ s hs
    refine ⟨(n : R) • ⟨_, hm⟩, (m : R) • ⟨_, hn⟩, Subtype.ext ?_⟩
    have u : ∀ a : R⁰, algebraMap R K a ≠ 0 := fun a => by
      rw [IsScalarTower.algebraMap_apply R F K]
      exact ((IsLocalization.map_units F a).map _).ne_zero
    change (z : K) = ((n : R) • (m : R) • r) / ((m : R) • (n : R) • s)
    simp only [Algebra.smul_def]
    rw [e, mul_left_comm, mul_div_mul_left _ _ (u m), mul_div_mul_left _ _ (u n)]
  exact IsIntegralClosure.finite A F⟮ψ⟯ K _

theorem v297793 : FinitePresentation R (v911682 R ψ) := by
  have := v327114 R F hψ
  have : FiniteType R (Algebra.adjoin R {ψ}) := FiniteType.adjoin_of_finite (Set.finite_singleton ψ)
  have h : FiniteType R (integralClosure (Algebra.adjoin R {ψ}) K) := this.trans inferInstance
  exact FinitePresentation.of_finiteType.1 h

theorem w795695 [Smooth F (v911682 F ψ)] : ∃ c : R, c ≠ 0 ∧ ∀ (O : Type) [CommRing O] [Algebra R O] [Algebra O K]
    [IsScalarTower R O K] (M : Submonoid R) [IsLocalization M O], c ∈ M → FormallySmooth O (v911682 O ψ) := by
  have := v297793 R F hψ
  let _ := v926054 R F (le R F ψ)
  have := v807956 R F ψ R⁰
  have := (w071617 R F (le R F ψ)).2.1
  have := FormallySmooth.of_isLocalization (R := R) (Rₘ := F) R⁰
  have := FormallySmooth.comp R F (v911682 F ψ)
  obtain ⟨c, hc, h⟩ := w946033 R (v911682 R ψ) (v911682 F ψ) R⁰
  refine ⟨c, nonZeroDivisors.ne_zero hc, fun O _ _ _ _ M _ hM => ?_⟩
  let _ := v926054 R O (le R O ψ)
  have := v807956 R O ψ M
  have := (w071617 R O (le R O ψ)).2.1
  have := up R (Localization.Away (algebraMap R (v911682 R ψ) c)) (v911682 O ψ) (N := .powers _)
    (N' := algebraMapSubmonoid (v911682 R ψ) M) (Submonoid.powers_le.2 ⟨c, hM, rfl⟩)
  exact FormallySmooth.localization_base M

end

end w439130.w893729.w133511
