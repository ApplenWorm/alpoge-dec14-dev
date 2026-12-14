import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section w067256
open AlgebraicGeometry CategoryTheory RingHom

local instance w012302 :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtSource

local instance w824203 :
    IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

theorem w518953 {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (O : X.Opens)
    (hU : IsAffineOpen U) (hO : IsAffineOpen O) (e : O ≤ f ⁻¹ᵁ U)
    (hf : IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f.resLE U O e) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine O.toScheme := hO
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)]
  have : (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1))).RespectsIso :=
    toMorphismProperty_respectsIso_iff.mp <|
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension 1)).respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff
    (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1)))
    (arrowResLEAppIso f U O e)).mpr
      (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hf)

theorem w701464 {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (r : B) [IsLocalization.Away r C]
    (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r)) :
    IsStandardSmoothOfRelativeDimension 1 ((algebraMap B C).comp (algebraMap A B)) := by
  rw [← isStandardSmoothOfRelativeDimension_algebraMap] at h
  convert isStandardSmoothOfRelativeDimension_respectsIso.1 _
    (IsLocalization.algEquiv (.powers r) (Localization.Away r) C).toRingEquiv h
  ext a
  simp [IsScalarTower.algebraMap_apply A B (Localization.Away r)]

theorem w452735 {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (H : ∀ x ∈ f ⁻¹ᵁ V, ∃ (U : Y.Opens) (_ : IsAffineOpen U) (O : X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ f ⁻¹ᵁ U), x ∈ O ∧ IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f ∣_ V) := by
  choose U hU O hO e w538510 hQ using fun x : (f ⁻¹ᵁ V).toScheme => H x.1 x.2
  have hP : ∀ x, SmoothOfRelativeDimension 1 ((O x).ι ≫ f) := fun x => by
    have := w518953 f (U x) (O x) (hU x) (hO x) (e x) (hQ x)
    rw [← Scheme.Hom.resLE_comp_ι f (e x)]
    exact (inferInstance : SmoothOfRelativeDimension (1 + 0) (f.resLE (U x) (O x) (e x) ≫ (U x).ι))
  let g := fun x => (O x).ι ∣_ (f ⁻¹ᵁ V)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun x => (g x).opensRange) ?_ fun x => ?_
  · rw [eq_top_iff]
    rintro x -
    simp only [TopologicalSpace.Opens.mem_iSup]
    refine ⟨x, ⟨⟨x.1, w538510 x⟩, x.2⟩, ?_⟩
    apply Subtype.ext
    exact (morphismRestrict_base_coe (O x).ι (f ⁻¹ᵁ V) ⟨⟨x.1, w538510 x⟩, x.2⟩).trans rfl
  · rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (g x) (g x).opensRange.ι (by simp),
      Category.assoc]
    refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
    have := IsZariskiLocalAtTarget.restrict (P := @SmoothOfRelativeDimension 1) (hP x) V
    rwa [morphismRestrict_comp] at this


theorem w110921 (hS : v603435) (hC : w518864) (Φ : w919280)
    (z : Φ.X) (hz : Φ.v412393 z) :
    ∃ (U : Φ.T.Opens) (_ : IsAffineOpen U) (O : Φ.X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ Φ.π ⁻¹ᵁ U), z ∈ O ∧
        IsStandardSmoothOfRelativeDimension 1 (Φ.π.appLE U O e).hom := by
  obtain ⟨χ, w237796⟩ := Φ.w196662 z
  obtain ⟨a, ha⟩ := ((hC Φ).2.2 χ z w237796).mp hz
  have hmem : ∀ b : Γ(Φ.X, χ.U), z ∈ Φ.X.basicOpen b ↔
      b ∉ (χ.affine.primeIdealOf ⟨z, w237796⟩).asIdeal := fun b => by
    have e1 := SetLike.ext_iff.mp (χ.affine.fromSpec_preimage_basicOpen b)
      (χ.affine.primeIdealOf ⟨z, w237796⟩)
    have e2 : χ.affine.fromSpec (χ.affine.primeIdealOf ⟨z, w237796⟩) ∈ Φ.X.basicOpen b ↔
        χ.affine.primeIdealOf ⟨z, w237796⟩ ∈ PrimeSpectrum.basicOpen b := e1
    rw [χ.affine.fromSpec_primeIdealOf] at e2
    exact e2.trans (PrimeSpectrum.mem_basicOpen _ _)
  obtain ⟨r, hr, w387345⟩ := hS χ.A χ.B χ.δ χ.w829620 _
    (χ.affine.primeIdealOf ⟨z, w237796⟩).isPrime ⟨a, (hmem _).mp ha⟩
  refine ⟨χ.V, χ.w250295, _, χ.affine.basicOpen r, (Φ.X.basicOpen_le r).trans χ.le,
    (hmem r).mpr hr, ?_⟩
  let _ : Algebra χ.B Γ(Φ.X, Φ.X.basicOpen r) :=
    (Φ.X.presheaf.map (homOfLE (Φ.X.basicOpen_le r)).op).hom.toAlgebra
  have : IsLocalization.Away r Γ(Φ.X, Φ.X.basicOpen r) := χ.affine.isLocalization_basicOpen r
  have key := w701464 (A := χ.A) (C := Γ(Φ.X, Φ.X.basicOpen r)) r w387345
  have heq : (Φ.π.appLE χ.V (Φ.X.basicOpen r) ((Φ.X.basicOpen_le r).trans χ.le)).hom =
      (algebraMap χ.B Γ(Φ.X, Φ.X.basicOpen r)).comp (algebraMap χ.A χ.B) := by
    rw [← Scheme.Hom.appLE_map _ χ.le (homOfLE (Φ.X.basicOpen_le r)).op]
    rfl
  rw [heq]
  exact key

end w067256

theorem w072459 : w228479 := by
  intro _ hS hC Φ V hV
  refine w452735 Φ.π V fun x hx => ?_
  exact w110921 hS hC Φ x (hV _ hx x rfl)

end w439130.w285463.v861911
