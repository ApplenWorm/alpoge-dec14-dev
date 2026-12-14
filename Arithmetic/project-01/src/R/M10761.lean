import Mathlib
import R.M92452
import R.M25534
import R.M15972

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace w947660

namespace w694951

private theorem w838168 {C : Type w} [Category.{v} C] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (H : IsPushout f g inl inr) (e : P ≅ Q) :
    IsPushout f g (inl ≫ e.hom) (inr ≫ e.hom) := by
  have t : IsPushout (𝟙 X) inl (inl ≫ e.hom) e.hom := IsPushout.of_horiz_isIso ⟨by simp⟩
  have h := H.paste_horiz t
  simpa using h

private theorem w943471 {S R B B' : CommRingCat.{u}} {f : S ⟶ R}
    {f' : S ⟶ B'} {g : R ⟶ B} {g' : B' ⟶ B} (H : IsPushout f f' g g') :
    IsPullback (Spec.map g) (Spec.map g') (Spec.map f) (Spec.map f') :=
  (H.op.map Scheme.Spec).flip

private theorem w571333 {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : RingHom.IsStandardSmooth (CommRingCat.Hom.hom f)) :
    AlgebraicGeometry.Smooth (Spec.map f) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr hf.smooth

theorem w440077 {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom ((V.ι ≫ h).appTop)) := by
  obtain ⟨_, _, V₀, w846249, w576740, _, _⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth h y
  have w635673 : V₀ ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have w387345 : RingHom.Smooth (CommRingCat.Hom.hom (h.appLE ⊤ V₀ w635673)) :=
    AlgebraicGeometry.HasRingHomProperty.appLE (@AlgebraicGeometry.Smooth) h inferInstance
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ ⟨V₀, w846249⟩ w635673
  obtain ⟨s, hs, w592180⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      (RingHom.smooth_iff_locally_isStandardSmooth.mp w387345)
  obtain ⟨t, w082701, w500833⟩ : ∃ t ∈ s, y ∈ Y.basicOpen t := by
    by_contra hcon
    push Not at hcon
    have h2 : Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y w576740)) ''
          (↑s : Set ↑Γ(Y, V₀)))
        ≤ IsLocalRing.maximalIdeal ↑(Y.presheaf.stalk y) := by
      rw [Ideal.span_le]
      rintro z ⟨u, hu, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun w916552 => hcon u (Finset.mem_coe.mp hu) ((Y.mem_basicOpen u y w576740).mpr w916552))
    have h1 : (1 : ↑(Y.presheaf.stalk y)) ∈
        Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y w576740)) ''
          (↑s : Set ↑Γ(Y, V₀))) := by
      rw [← Ideal.map_span, hs, Ideal.map_top]
      exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (h2 h1))
  have w399561 : Y.basicOpen t ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have w400025 : (⊤ : (Y.basicOpen t).toScheme.Opens) ≤ (Y.basicOpen t).ι ⁻¹ᵁ (Y.basicOpen t) := by
    simp
  have : IsLocalization.Away t ↑Γ(Y, Y.basicOpen t) := w846249.isLocalization_basicOpen t
  have w230577 := w592180 t w082701 ↑Γ(Y, Y.basicOpen t)
  have hA : RingHom.IsStandardSmooth
      (CommRingCat.Hom.hom (h.appLE ⊤ (Y.basicOpen t) w399561)) := by
    have h0 : h.appLE ⊤ V₀ w635673 ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op
        = h.appLE ⊤ (Y.basicOpen t) w399561 :=
      AlgebraicGeometry.Scheme.Hom.appLE_map h w635673 (homOfLE (Y.basicOpen_le t)).op
    rw [← h0, CommRingCat.hom_comp]
    exact w230577
  refine ⟨Y.basicOpen t, w500833, w846249.basicOpen t, ?_⟩
  have hfin : ((Y.basicOpen t).ι ≫ h).appTop
      = h.appLE ⊤ (Y.basicOpen t) w399561 ≫
        (Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ w400025 := by
    rw [AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
    exact (AlgebraicGeometry.Scheme.Hom.appLE_eq_app ((Y.basicOpen t).ι ≫ h)).symm
  rw [hfin, CommRingCat.hom_comp]
  exact RingHom.isStandardSmooth_respectsIso.1 _
    (asIso ((Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ w400025)).commRingCatIsoToRingEquiv hA

theorem w881638 {S R B : CommRingCat.{u}} (f : S ⟶ R)
    (hf : Function.Surjective ⇑(CommRingCat.Hom.hom f)) (g : R ⟶ B)
    (hg : RingHom.IsStandardSmooth (CommRingCat.Hom.hom g)) :
    ∃ (B' : CommRingCat.{u}) (f' : S ⟶ B') (g' : B' ⟶ B),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom f') ∧
        Function.Surjective ⇑(CommRingCat.Hom.hom g') ∧
        CategoryTheory.IsPushout f f' g g' := by
  let _ : Algebra (↑S : Type u) (↑R : Type u) := (CommRingCat.Hom.hom f).toAlgebra
  let _ : Algebra (↑R : Type u) (↑B : Type u) := (CommRingCat.Hom.hom g).toAlgebra
  let _ : Algebra (↑S : Type u) (↑B : Type u) :=
    ((CommRingCat.Hom.hom g).comp (CommRingCat.Hom.hom f)).toAlgebra
  have : IsScalarTower (↑S : Type u) (↑R : Type u) (↑B : Type u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmooth (↑R : Type u) (↑B : Type u) := hg
  obtain ⟨B', w592854, w595158, w357546, hss, w289228, e, he⟩ :=
    w291920.w069491 (↑S : Type u) (↑R : Type u) (↑B : Type u) hf
  have hcoe : ∀ x : (↑R : Type u) ⊗[(↑S : Type u)] B',
      (CommRingCat.Hom.hom (RingEquiv.toCommRingCatIso e.toRingEquiv).hom) x = e x :=
    fun _ => rfl
  have w779677 : ∀ r : (↑R : Type u),
      (algebraMap (↑R : Type u) (↑B : Type u)) r = (CommRingCat.Hom.hom g) r := fun _ => rfl
  have key := w838168
    (CommRingCat.isPushout_tensorProduct (↑S : Type u) (↑R : Type u) B')
    (RingEquiv.toCommRingCatIso e.toRingEquiv)
  have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (↑R : Type u) →+* ((↑R : Type u) ⊗[(↑S : Type u)] B')) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom = g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simpa [hcoe, w779677] using e.commutes r
  have e2 : CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : B' →ₐ[(↑S : Type u)]
        ((↑R : Type u) ⊗[(↑S : Type u)] B')).toRingHom) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom
      = CommRingCat.ofHom w357546.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun b => ?_
    simpa [hcoe] using he b
  rw [e1, e2] at key
  exact ⟨CommRingCat.of B', CommRingCat.ofHom (algebraMap (↑S : Type u) B'),
    CommRingCat.ofHom w357546.toRingHom, RingHom.isStandardSmooth_algebraMap.mpr ‹_›, w289228, key⟩

theorem w387670 {X A Y : Scheme.{u}} [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine A] (i : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion i]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (A₀ : Scheme.{u})
      (_ : AlgebraicGeometry.IsAffine A₀) (f : A₀ ⟶ A) (_ : AlgebraicGeometry.Smooth f)
      (j : V.toScheme ⟶ A₀) (_ : AlgebraicGeometry.IsClosedImmersion j),
      CategoryTheory.IsPullback j (V.ι ≫ h) f i := by
  obtain ⟨V, hyV, hV, hss⟩ := w440077 h y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  obtain ⟨B', f', g', hf', hg', hpo⟩ :=
    w881638 (i.appTop)
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
      ((V.ι ≫ h).appTop) hss
  have : AlgebraicGeometry.Smooth (Spec.map f') := w571333 f' hf'
  have : AlgebraicGeometry.IsClosedImmersion (Spec.map g') :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hg'
  refine ⟨V, hyV, hV, Spec B', inferInstance, Spec.map f' ≫ A.isoSpec.inv, inferInstance,
    V.toScheme.isoSpec.hom ≫ Spec.map g', inferInstance, ?_⟩
  refine (w943471 hpo).flip.of_iso V.toScheme.isoSpec.symm (Iso.refl _)
    X.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality (V.ι ≫ h)
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality i

theorem v008423 {P B X A : Scheme.{u}} (pb : P ⟶ B) (w322294 : P ⟶ X)
    (b : B ⟶ A) (x : X ⟶ A) (H : CategoryTheory.IsPullback pb w322294 b x) (U : A.Opens)
    (hle : pb ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ w322294 ⁻¹ᵁ (x ⁻¹ᵁ U)) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U))
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict w322294 (x ⁻¹ᵁ U))
      (AlgebraicGeometry.morphismRestrict b U)
      (AlgebraicGeometry.morphismRestrict x U) := by
  have t := _root_.AlgebraicGeometry.isPullback_morphismRestrict x U
  have s := _root_.AlgebraicGeometry.isPullback_morphismRestrict pb (b ⁻¹ᵁ U)
  have s2 := s.paste_vert H
  have p : (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U)) ≫
      (AlgebraicGeometry.morphismRestrict b U) =
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict w322294 (x ⁻¹ᵁ U)) ≫
        (AlgebraicGeometry.morphismRestrict x U) := by
    rw [← cancel_mono U.ι]
    simp [AlgebraicGeometry.morphismRestrict_ι, H.w]
  refine IsPullback.of_bot ?_ p t
  have e1 : (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict w322294 (x ⁻¹ᵁ U)) ≫ (x ⁻¹ᵁ U).ι
      = (pb ⁻¹ᵁ (b ⁻¹ᵁ U)).ι ≫ w322294 := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  have e2 : (AlgebraicGeometry.morphismRestrict b U) ≫ U.ι = (b ⁻¹ᵁ U).ι ≫ b :=
    AlgebraicGeometry.morphismRestrict_ι b U
  rw [e1, e2]
  exact s2

end w694951

theorem w999504 :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsAffine X]
      (w043532 : X ⟶ Spec (CommRingCat.of k)) (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
      (w191004 : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth w191004]
      [AlgebraicGeometry.LocallyOfFiniteType w191004]
      (w512553 : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion w512553],
      w512553 ≫ w191004 = w043532 →
      ∀ (Y : Scheme.{u}) (w864074 : Y ⟶ Spec (CommRingCat.of k)) (φ : Y ⟶ X)
        [AlgebraicGeometry.Smooth φ], φ ≫ w043532 = w864074 → ∀ y : ↥Y,
        ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (g : Γ(A, ⊤))
          (_ : (φ ≫ w512553).base y ∈ A.basicOpen g) (B : Scheme.{u})
          (_ : AlgebraicGeometry.IsAffine B) (pB : B ⟶ Spec (CommRingCat.of k))
          (_ : AlgebraicGeometry.Smooth pB) (_ : AlgebraicGeometry.LocallyOfFiniteType pB)
          (q : B ⟶ (A.basicOpen g).toScheme) (_ : AlgebraicGeometry.Smooth q)
          (_ : ∀ a : ↥((A.basicOpen g).toScheme), ∃ b : ↥B, q.base b = a)
          (_ : q ≫ (A.basicOpen g).ι ≫ w191004 = pB)
          (w888800 : V.toScheme ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion w888800)
          (ψ : V.toScheme ⟶ (w512553 ⁻¹ᵁ A.basicOpen g).toScheme),
          ψ ≫ (w512553 ⁻¹ᵁ A.basicOpen g).ι = V.ι ≫ φ ∧
            CategoryTheory.IsPullback w888800 ψ q
              (AlgebraicGeometry.morphismRestrict w512553 (A.basicOpen g)) := by
  intro k _ X _ w043532 A _ w191004 _ _ w512553 _ _ Y w864074 φ _ _ y
  obtain ⟨V, hyV, hV, A₀, hA₀, w427552, hfA, j, hj, Hsq⟩ :=
    w694951.w387670 w512553 φ y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  have : AlgebraicGeometry.IsAffine A₀ := hA₀
  have : AlgebraicGeometry.Smooth w427552 := hfA
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have w403120 : w427552.base (j.base ⟨y, hyV⟩) = (φ ≫ w512553).base y := by
    have hw : (j ≫ w427552).base ⟨y, hyV⟩ = ((V.ι ≫ φ) ≫ w512553).base ⟨y, hyV⟩ := by rw [Hsq.w]
    exact hw
  have hmem : (φ ≫ w512553).base y ∈ Set.range w427552.base := ⟨j.base ⟨y, hyV⟩, w403120⟩
  obtain ⟨w459656, ⟨w443908, ⟨g, rfl⟩, rfl⟩, hpU, w455757⟩ :=
    (AlgebraicGeometry.isBasis_basicOpen A).exists_subset_of_mem_open hmem
      w427552.isOpenMap.isOpen_range
  have hle : j ⁻¹ᵁ (w427552 ⁻¹ᵁ A.basicOpen g) ≤ (V.ι ≫ φ) ⁻¹ᵁ (w512553 ⁻¹ᵁ A.basicOpen g) := by
    have w214820 : (j ≫ w427552) ⁻¹ᵁ A.basicOpen g = ((V.ι ≫ φ) ≫ w512553) ⁻¹ᵁ A.basicOpen g := by
      rw [Hsq.w]
    exact le_of_eq w214820
  have w171901 := w694951.v008423 j (V.ι ≫ φ) w427552 w512553 Hsq
    (A.basicOpen g) hle
  have w908729 : AlgebraicGeometry.IsAffineOpen (w427552 ⁻¹ᵁ A.basicOpen g) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top A₀).basicOpen _
  have : AlgebraicGeometry.IsAffine (w427552 ⁻¹ᵁ A.basicOpen g).toScheme := w908729
  have w799750 : AlgebraicGeometry.IsAffineOpen (j ⁻¹ᵁ (w427552 ⁻¹ᵁ A.basicOpen g)) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen, AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top V.toScheme).basicOpen _
  have : AlgebraicGeometry.IsAffine (j ⁻¹ᵁ (w427552 ⁻¹ᵁ A.basicOpen g)).toScheme := w799750
  set W : V.toScheme.Opens := j ⁻¹ᵁ (w427552 ⁻¹ᵁ A.basicOpen g)
  have hrange : Set.range (W.ι ≫ V.ι).base = Set.range ((W.ι ≫ V.ι).opensRange).ι.base := by
    simp
  obtain ⟨e, w959200⟩ : ∃ e : W.toScheme ≅ ((W.ι ≫ V.ι).opensRange).toScheme,
      e.hom ≫ ((W.ι ≫ V.ι).opensRange).ι = W.ι ≫ V.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (W.ι ≫ V.ι) _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h1 : e.inv ≫ (W.ι ≫ V.ι) = ((W.ι ≫ V.ι).opensRange).ι := by
    rw [Iso.inv_comp_eq]
    exact w959200.symm
  have w342551 : AlgebraicGeometry.IsAffineOpen ((W.ι ≫ V.ι).opensRange) :=
    AlgebraicGeometry.isAffineOpen_opensRange (W.ι ≫ V.ι)
  have w782347 : y ∈ (W.ι ≫ V.ι).opensRange := by
    show y ∈ Set.range (W.ι ≫ V.ι).base
    refine ⟨⟨⟨y, hyV⟩, ?_⟩, rfl⟩
    show w427552.base (j.base ⟨y, hyV⟩) ∈ A.basicOpen g
    rw [w403120]
    exact hpU
  have w251691 : ∀ a : ↥((A.basicOpen g).toScheme),
      ∃ b : ↥((w427552 ⁻¹ᵁ A.basicOpen g).toScheme),
        (AlgebraicGeometry.morphismRestrict w427552 (A.basicOpen g)).base b = a := by
    intro a
    obtain ⟨x, hx⟩ := w455757 a.2
    have w940419 : x ∈ w427552 ⁻¹ᵁ A.basicOpen g := by
      show w427552.base x ∈ A.basicOpen g
      rw [hx]
      exact a.2
    refine ⟨⟨x, w940419⟩, Subtype.ext ?_⟩
    have hb := AlgebraicGeometry.morphismRestrict_base_coe w427552 (A.basicOpen g)
      (⟨x, w940419⟩ : ↥(w427552 ⁻¹ᵁ A.basicOpen g))
    exact hb.trans hx
  have hψ' : V.toScheme.homOfLE hle ≫
      (AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (w512553 ⁻¹ᵁ A.basicOpen g) ≫
        (w512553 ⁻¹ᵁ A.basicOpen g).ι) = W.ι ≫ V.ι ≫ φ := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  refine ⟨(W.ι ≫ V.ι).opensRange, w782347, w342551, g, hpU, (w427552 ⁻¹ᵁ A.basicOpen g).toScheme,
    inferInstance,
    (AlgebraicGeometry.morphismRestrict w427552 (A.basicOpen g)) ≫ (A.basicOpen g).ι ≫ w191004,
    inferInstance, inferInstance,
    AlgebraicGeometry.morphismRestrict w427552 (A.basicOpen g), inferInstance, w251691, rfl,
    e.inv ≫ AlgebraicGeometry.morphismRestrict j (w427552 ⁻¹ᵁ A.basicOpen g), inferInstance,
    e.inv ≫ (V.toScheme.homOfLE hle ≫
      AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (w512553 ⁻¹ᵁ A.basicOpen g)), ?_, ?_⟩
  · rw [← h1]
    simp only [Category.assoc]
    rw [hψ']
  · refine w171901.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

end w947660

end
