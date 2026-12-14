import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w221399

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

lemma w595776 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  simp only [spec, ← Spec.map_comp]
  rfl

lemma w080508 {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spec f = spec g) :
    f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

lemma v395535 {C V L : Type} [CommRing C] [CommRing V] [CommRing L] (i : V →+* L)
    (hi : Function.Injective i) (g : C →+* L) (hg : ∀ c, ∃ v, i v = g c) :
    ∃ h : C →+* V, i.comp h = g := by
  choose f hf using hg
  let h : C →+* V :=
    { toFun := f
      map_one' := hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf])
      map_zero' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf]) }
  refine ⟨h, ?_⟩
  ext c
  exact hf c

lemma v406976 (ψ : K) : Algebra.adjoin R {ψ} ≤ v911682 R ψ := by
  intro x hx
  show IsIntegral (Algebra.adjoin R {ψ}) x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin R {ψ}))

lemma w564225 (ψ : K) : ψ ∈ v911682 R ψ := v406976 ψ (Algebra.subset_adjoin rfl)


lemma w937139 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ : K)
    (c : Spec (.of (v911682 R ψ)) ⟶ X) (hc : c ≫ t = spec (algebraMap R (v911682 R ψ)))
    (S : ValuativeCommSq t) (χ : v911682 R ψ →+* S.K) (hi : S.i₁ = spec χ ≫ c)
    (hψ : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, w564225 ψ⟩) : S.commSq.HasLift := by
  set σ : R →+* S.R := (Spec.preimage S.i₂).hom with w978826
  have hσ : S.i₂ = spec σ := by simp [spec, σ]
  have hR : χ.comp (algebraMap R (v911682 R ψ)) = (algebraMap S.R S.K).comp σ := by
    apply w080508
    rw [← w595776, ← w595776, ← hc, ← Category.assoc, ← hi, ← hσ]
    exact S.commSq.w
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hT : ∀ y (hy : y ∈ Algebra.adjoin R {ψ}),
      ∃ v, algebraMap S.R S.K v = χ ⟨y, v406976 ψ hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hψ
    | algebraMap r =>
      exact ⟨σ r, (congrArg (fun g => g r) hR).symm⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨v, w573381⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v + w, ?_⟩
      rw [map_add, w573381, hw, ← map_add]
      rfl
    | mul x y hx hy ihx ihy =>
      obtain ⟨v, w573381⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v * w, ?_⟩
      rw [map_mul, w573381, hw, ← map_mul]
      rfl
  let w289926 : Algebra.adjoin R {ψ} →+* v911682 R ψ :=
    (Subalgebra.inclusion (v406976 ψ)).toRingHom
  obtain ⟨τ, hτ⟩ := v395535 (algebraMap S.R S.K) hinj (χ.comp w289926) (fun y => hT y.1 y.2)
  have hA : ∀ x : v911682 R ψ, ∃ v, algebraMap S.R S.K v = χ x := by
    intro x
    obtain ⟨q, hq, w255491⟩ := (x.2 : IsIntegral (Algebra.adjoin R {ψ}) (x : K))
    have h0 : q.eval₂ w289926 x = 0 := by
      apply Subtype.val_injective
      have := Polynomial.hom_eval₂ q w289926 (v911682 R ψ).val.toRingHom x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
      rw [this]
      exact w255491
    have hint : IsIntegral S.R (χ x) := by
      refine ⟨q.map τ, hq.map τ, ?_⟩
      rw [Polynomial.eval₂_map, hτ, ← Polynomial.hom_eval₂, h0, map_zero]
    exact (IsIntegrallyClosed.isIntegral_iff.mp hint)
  obtain ⟨ρ, hρ⟩ := v395535 (algebraMap S.R S.K) hinj χ hA
  refine ⟨⟨{ l := spec ρ ≫ c, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change spec (algebraMap S.R S.K) ≫ spec ρ ≫ c = S.i₁
    rw [← Category.assoc, w595776, hρ, hi]
  · rw [Category.assoc, hc, w595776, hσ]
    congr 1
    apply RingHom.ext
    intro r
    apply hinj
    have := congrArg (fun g => g r) hR
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this, ← hρ]
    rfl

lemma v252525 {X : Scheme.{0}} {A B D : Subalgebra R K} (hA : A ≤ D) (hB : B ≤ D)
    (w032096 : Spec (.of A) ⟶ X) (w246440 : Spec (.of B) ⟶ X)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ w032096 =
      spec (Subalgebra.inclusion hB).toRingHom ≫ w246440)
    (ψ ψ' : K) (hψ : ψ ∈ A) (hψ' : ψ' ∈ B) (hpp : ψ * ψ' = 1)
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ A)
    {L : Type} [Field L] (χ : A →+* L) (hχ : χ ⟨ψ, hψ⟩ ≠ 0) (i : Spec (.of L) ⟶ X)
    (hi : i = spec χ ≫ w032096) :
    ∃ χ' : B →+* L, i = spec χ' ≫ w246440 ∧ χ' ⟨ψ', hψ'⟩ * χ ⟨ψ, hψ⟩ = 1 := by
  let : Algebra A D := (Subalgebra.inclusion hA).toRingHom.toAlgebra
  have hunit : IsUnit (algebraMap A D ⟨ψ, hψ⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨ψ', hB hψ'⟩, Subtype.ext hpp⟩
  have hloc : IsLocalization (Submonoid.powers (⟨ψ, hψ⟩ : A)) D := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      exact hunit.pow n
    · intro z
      obtain ⟨n, hn⟩ := (hD z).mp z.2
      refine ⟨(⟨ψ ^ n * z, hn⟩, ⟨⟨ψ, hψ⟩ ^ n, n, rfl⟩), ?_⟩
      apply Subtype.ext
      change (z : K) * (ψ ^ n) = ψ ^ n * z
      ring
    · intro x y hxy
      exact ⟨1, by rw [Subalgebra.inclusion_injective hA hxy]⟩
  have hg : ∀ y : Submonoid.powers (⟨ψ, hψ⟩ : A), IsUnit (χ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hχ).pow n
  let η : D →+* L := IsLocalization.lift hg
  have hη : η.comp (algebraMap A D) = χ := IsLocalization.lift_comp hg
  refine ⟨η.comp (Subalgebra.inclusion hB).toRingHom, ?_, ?_⟩
  · rw [hi, ← w595776, Category.assoc, ← w, ← Category.assoc, w595776]
    congr 2
    exact hη.symm
  · have h1 :
        (Subalgebra.inclusion hB).toRingHom ⟨ψ', hψ'⟩ * algebraMap A D ⟨ψ, hψ⟩ = 1 :=
      Subtype.ext (by rw [mul_comm]; exact hpp)
    rw [← hη, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h1, map_one]

lemma w932359 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ ψ' : K) (hpp : ψ * ψ' = 1)
    (c : Spec (.of (v911682 R ψ)) ⟶ X) (c' : Spec (.of (v911682 R ψ')) ⟶ X)
    [IsOpenImmersion c]
    (hc : c ≫ t = spec (algebraMap R (v911682 R ψ)))
    (hc' : c' ≫ t = spec (algebraMap R (v911682 R ψ')))
    {D : Subalgebra R K} (hA : v911682 R ψ ≤ D) (hB : v911682 R ψ' ≤ D)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ c =
      spec (Subalgebra.inclusion hB).toRingHom ≫ c')
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ v911682 R ψ)
    (S : ValuativeCommSq t) (hS : S.i₁ default ∈ Set.range c) : S.commSq.HasLift := by
  have hsub : Set.range S.i₁ ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  set f := IsOpenImmersion.lift c S.i₁ hsub with hf
  set χ := (Spec.preimage f).hom with hχ
  have hi : S.i₁ = spec χ ≫ c := by
    rw [← IsOpenImmersion.lift_fac c S.i₁ hsub, ← hf]
    simp [spec, χ]
  by_cases w573381 : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, w564225 ψ⟩
  · exact w937139 t ψ c hc S χ hi w573381
  · have w713276 : χ ⟨ψ, w564225 ψ⟩ ≠ 0 := fun h0 => w573381 ⟨0, by rw [map_zero, h0]⟩
    obtain ⟨χ', hi', h1⟩ :=
      v252525 hA hB c c' w ψ ψ' (w564225 ψ) (w564225 ψ') hpp hD χ w713276 S.i₁ hi
    refine w937139 t ψ' c' hc' S χ' hi' ?_
    rcases ValuationRing.isInteger_or_isInteger S.R (χ ⟨ψ, w564225 ψ⟩) with h | h
    · obtain ⟨v, hv'⟩ := h
      exact absurd ⟨v, hv'⟩ w573381
    · obtain ⟨v, hv'⟩ := h
      refine ⟨v, ?_⟩
      rw [hv']
      exact (eq_inv_of_mul_eq_one_left h1).symm

end w221399

open CategoryTheory AlgebraicGeometry

theorem w279613 : w740782 := by
  intro w911307 w143018 R K _ _ _ φ G hφ
  have := G.w745998
  have := G.w666647
  let 𝒰 : G.X.OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun i => cond i (Spec (.of (v911682 R φ))) (Spec (.of (v911682 R φ⁻¹))))
    (fun i => match i with
      | true => G.a
      | false => G.b)
    (by
      intro x
      have hx : x ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (by intro i; cases i <;> assumption)
  have hmem : φ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert _ _
  have w455385 : φ⁻¹ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert_of_mem _ rfl
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨fun hfin => ?_, fun w387345 => ?_⟩
  · have hft : ∀ ψ : K,
        Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K) →
          RingHom.FiniteType (algebraMap R (v911682 R ψ)) := by
      intro ψ h
      have h1 : RingHom.FiniteType (algebraMap R (Algebra.adjoin R {ψ})) :=
        RingHom.finiteType_algebraMap.mpr
          (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ψ))
      have h2 : RingHom.FiniteType
          (algebraMap (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      exact h2.comp h1
    have hsep := w143018 R K φ G
    have w974165 : LocallyOfFiniteType G.t := by
      refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 (fun i => ?_)
      cases i
      · change LocallyOfFiniteType (G.b ≫ G.t)
        rw [G.w771102, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ w455385))
      · change LocallyOfFiniteType (G.a ≫ G.t)
        rw [G.w375495, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ hmem))
    have w359596 : CompactSpace G.X := by
      refine ⟨?_⟩
      rw [← G.cover]
      exact (isCompact_range G.a.continuous).union (isCompact_range G.b.continuous)
    have hqc : QuasiCompact G.t :=  inferInstance
    have huc : UniversallyClosed G.t := by
      refine UniversallyClosed.of_valuativeCriterion G.t (fun S => ?_)
      have hA := (w911307 R K φ hφ).1
      have hB := (w911307 R K φ⁻¹ (inv_ne_zero hφ)).1
      rw [inv_inv, sup_comm] at hB
      have hx : S.i₁ default ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with h | h
      · exact w221399.w932359 G.t φ φ⁻¹ (mul_inv_cancel₀ hφ) G.a G.b G.w375495 G.w771102
          le_sup_left le_sup_right G.meet.w hA S h
      · exact w221399.w932359 G.t φ⁻¹ φ (inv_mul_cancel₀ hφ) G.b G.a G.w771102 G.w375495
          le_sup_right le_sup_left G.meet.w.symm hB S h
    exact { toIsSeparated := hsep, toUniversallyClosed := huc, toLocallyOfFiniteType := w974165 }
  · refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 (fun i => ?_)
    cases i
    · change Smooth (G.b ≫ G.t)
      rw [G.w771102, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (w387345 _ w455385))
    · change Smooth (G.a ≫ G.t)
      rw [G.w375495, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (w387345 _ hmem))

end w439130.w285463
