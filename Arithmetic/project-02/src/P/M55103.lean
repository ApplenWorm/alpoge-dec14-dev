import P.M47192

noncomputable section

open Module

namespace w439130.w705092.w494574.v211053

private theorem w758697 (F A Ω : Type*) [Field F] [CharZero F] [CommRing A]
    [Algebra F A] [IsReduced A] [Module.Finite F A] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] :
    Nat.card (A →ₐ[F] Ω) = finrank F A := by
  classical
  refine le_antisymm (card_algHom_le_finrank F A Ω) ?_
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let _ (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hfin (m : MaximalSpectrum A) : Module.Finite F (A ⧸ m.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F m.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective F m.asIdeal)
  have hrank : finrank F A = ∑ m : MaximalSpectrum A, finrank F (A ⧸ m.asIdeal) := by
    rw [((IsArtinianRing.equivPi A).restrictScalars F).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
  have w441061 (m : MaximalSpectrum A) (φ : A ⧸ m.asIdeal →ₐ[F] Ω) :
      RingHom.ker (φ.comp (Ideal.Quotient.mkₐ F m.asIdeal)) = m.asIdeal := by
    ext x
    rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      map_eq_zero_iff φ (φ : A ⧸ m.asIdeal →+* Ω).injective, Ideal.Quotient.eq_zero_iff_mem]
  let f : (Σ m : MaximalSpectrum A, A ⧸ m.asIdeal →ₐ[F] Ω) → (A →ₐ[F] Ω) :=
    fun p => p.2.comp (Ideal.Quotient.mkₐ F p.1.asIdeal)
  have hinj : Function.Injective f := by
    rintro ⟨m, φ⟩ ⟨m', ψ⟩ h
    have hm : m = m' := by
      have := congrArg (fun g : A →ₐ[F] Ω => RingHom.ker g) h
      simp only [f, w441061] at this
      exact MaximalSpectrum.ext this
    subst hm
    have hφψ : φ = ψ := by
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact AlgHom.congr_fun h a
    rw [hφψ]
  calc finrank F A = ∑ m : MaximalSpectrum A, finrank F (A ⧸ m.asIdeal) := hrank
    _ = ∑ m : MaximalSpectrum A, Nat.card (A ⧸ m.asIdeal →ₐ[F] Ω) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.card_eq_fintype_card, AlgHom.card]
    _ = Nat.card (Σ m : MaximalSpectrum A, A ⧸ m.asIdeal →ₐ[F] Ω) := by
      rw [Nat.card_sigma]
    _ ≤ Nat.card (A →ₐ[F] Ω) := Nat.card_le_card_of_injective f hinj

theorem w503854 : v900361 := by
  intro F R _ _ _ _ I hI hfin
  classical
  have w418967 : IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  set n := finrank F (R ⧸ I)
  let Ω := AlgebraicClosure F
  let H := (R ⧸ I) →ₐ[F] Ω
  have hcard : Nat.card H = n := w758697 F (R ⧸ I) Ω
  have : Fintype H := Fintype.ofFinite H
  let e : Fin n ≃ H := (Fintype.equivFinOfCardEq ((Fintype.card_eq_nat_card).trans hcard)).symm
  let b := Module.finBasis F (R ⧸ I)
  let T : Set Ω := Set.range fun p : H × Fin n => p.1 (b p.2)
  let K := IntermediateField.adjoin F T
  have hT : ∀ φ : H, ∀ j, φ (b j) ∈ T := fun φ j => ⟨(φ, j), rfl⟩
  have hmem : ∀ (φ : H) (a : R ⧸ I), φ a ∈ K := by
    intro φ a
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    exact K.smul_mem (IntermediateField.subset_adjoin F T (hT φ j))
  have : Finite T := Set.finite_range _ |>.to_subtype
  have w539050 : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := NumberField.of_module_finite F K
  have hnormal : Normal F K := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨⟨φ, j⟩, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin F T (hT (σ.comp φ) j)
  have w779677 : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, hnormal⟩
  let θ : H → ((R ⧸ I) →ₐ[F] K) := fun φ => φ.codRestrict K.toSubalgebra (hmem φ)
  let χ : Fin n → R →ₐ[F] K := fun i => (θ (e i)).comp (Ideal.Quotient.mkₐ F I)
  have hχ : ∀ i f, ((χ i f : K) : Ω) = e i (Ideal.Quotient.mk I f) := fun _ _ => rfl
  have w855606 : ∀ σ τ : K ≃ₐ[F] K, (∀ i f, σ (χ i f) = τ (χ i f)) → σ = τ := by
    intro σ τ h
    have w107972 : ∀ (φ : H) a, σ (θ φ a) = τ (θ φ a) := by
      intro φ a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      have := h (e.symm φ) f
      simpa [χ] using this
    have hadj : (K.toSubalgebra : Subalgebra F Ω) = Algebra.adjoin F T :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    have hK : ∀ y, y ∈ Algebra.adjoin F T → y ∈ K := fun y hy => by
      rw [← IntermediateField.mem_toSubalgebra, hadj]; exact hy
    ext ⟨x, hx⟩
    have hx' : x ∈ Algebra.adjoin F T := by rwa [← hadj]
    induction hx' using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨φ, j⟩, rfl⟩ := hy
      exact congrArg Subtype.val (w107972 φ (b j))
    | algebraMap r =>
      have := (σ.commutes r).trans (τ.commutes r).symm
      exact congrArg Subtype.val this
    | add y z hy hz ihy ihz =>
      have hy' : y ∈ K := hK y hy
      have hz' : z ∈ K := hK z hz
      have := congrArg Subtype.val (map_add σ (⟨y, hy'⟩ : K) ⟨z, hz'⟩)
      have := congrArg Subtype.val (map_add τ (⟨y, hy'⟩ : K) ⟨z, hz'⟩)
      simp_all
    | mul y z hy hz ihy ihz =>
      have hy' : y ∈ K := hK y hy
      have hz' : z ∈ K := hK z hz
      have := congrArg Subtype.val (map_mul σ (⟨y, hy'⟩ : K) ⟨z, hz'⟩)
      have := congrArg Subtype.val (map_mul τ (⟨y, hy'⟩ : K) ⟨z, hz'⟩)
      simp_all
  let p : (K ≃ₐ[F] K) → Fin n → Fin n := fun σ i =>
    e.symm (K.val.comp ((σ : K →ₐ[F] K).comp (θ (e i))))
  have hp : ∀ σ i f, σ (χ i f) = χ (p σ i) f := by
    intro σ i f
    apply Subtype.ext
    rw [hχ]
    simp only [p, Equiv.apply_symm_apply]
    rfl
  have w369842 : ∀ σ, Function.Injective (p σ) := by
    intro σ i j hij
    apply e.injective
    ext a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 := hp σ i f
    have h2 := hp σ j f
    rw [hij, ← h2] at h1
    exact congrArg Subtype.val (σ.injective h1)
  let P : (K ≃ₐ[F] K) → Equiv.Perm (Fin n) := fun σ =>
    Equiv.ofBijective (p σ) (Finite.injective_iff_bijective.mp (w369842 σ))
  have w027417 : Function.Injective P := by
    intro σ τ h
    apply w855606
    intro i f
    rw [hp, hp]
    have := congrArg (fun π : Equiv.Perm (Fin n) => π i) h
    simp only [P, Equiv.ofBijective_apply] at this
    rw [this]
  refine ⟨K, inferInstance, inferInstance, inferInstance, χ, w779677, ?_, ?_, ?_, ?_⟩
  · rw [← IsGalois.card_aut_eq_finrank]
    calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Equiv.Perm (Fin n)) := Nat.card_le_card_of_injective P w027417
      _ = n.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro i j hij
    apply e.injective
    ext a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg Subtype.val (AlgHom.congr_fun hij f)
  · intro i f hf
    apply Subtype.ext
    rw [hχ, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    rfl
  · intro σ
    refine ⟨fun i => ⟨p σ i, hp σ i⟩, fun h => w855606 σ 1 fun i f => ?_⟩
    rw [h i f]
    rfl

end w439130.w705092.w494574.v211053
