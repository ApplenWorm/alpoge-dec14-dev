import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w677285

open CategoryTheory AlgebraicGeometry

attribute [local instance] w993481.w745998 w993481.w666647

theorem w673644 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : w993481 R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem v275329 {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : w993481 R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (v911682 R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (v911682 R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact w673644 G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.w771102]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.w375495]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : w993481 F φ)
    [IsIntegral G.X] (hA : w967832 (v911682 F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (v996365 G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (v911682 F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have w217862 : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes w217862) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (v911682 F φ))).functionField :=
    G.X.presheaf.stalkSpecializes w217862 ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (v911682 F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (v911682 F φ)) := inferInstanceAs (IsDomain (v911682 F φ))
  let _ : Algebra (CommRingCat.of (v911682 F φ)) (Spec (.of (v911682 F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (v911682 F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (v911682 F φ))
  let _ : Algebra (CommRingCat.of (v911682 F φ)) K := inferInstanceAs (Algebra (v911682 F φ) K)
  have : IsFractionRing (CommRingCat.of (v911682 F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (v911682 F φ)))
    (Spec (.of (v911682 F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (v911682 F φ)) ≫
        StructureSheaf.toStalk (v911682 F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.w375495]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (v911682 F φ)))).appTop ≫
      (Spec (.of (v911682 F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (v996365 G.t c) = algebraMap (CommRingCat.of (v911682 F φ))
      (Spec (.of (v911682 F φ))).functionField (algebraMap F (v911682 F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end w677285

theorem w701731 : w096316 := by
  intro hE w143018 w047115 hSR w282145 w669937 F K _ _ _ _ φ G hK hφ
  have hV : v510282 F K := hK.1
  have w018247 : φ ≠ 0 := hφ.ne_zero
  have w096076 : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (w047115 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((w143018 F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ w096076 ((w143018 F K hV).1 _ w096076)).1
  have : AlgebraicGeometry.IsProper G.t := (w282145 F K φ G w018247).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    w677285.v275329 G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := w669937 F K φ G hK hφ
  let C : w285463 F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := w285463.instIsIntegralX C
  obtain ⟨e, he⟩ := w677285.field (G := G) hcov.1
  have := G.w745998; have := G.w666647
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (v996365 C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, w677285.w673644 G⟩

end w439130.w285463
