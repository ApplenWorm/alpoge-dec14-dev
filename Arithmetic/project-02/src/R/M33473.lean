import Mathlib
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M77007
import R.M97060
import R.M26590
import R.M95754
import R.M17658
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w979390 {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (I : Ideal R) (r : R) :
    algebraMap (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) (Ideal.Quotient.mk I r)
      = Ideal.Quotient.mk (Ideal.map (algebraMap R A) I) (algebraMap R A r) := rfl

private theorem w717393 {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (I : Ideal R) (a : k) :
    algebraMap k (R ⧸ I) a = Ideal.Quotient.mk I (algebraMap k R a) := rfl

private theorem w258361 (k : Type u) [CommRing k] {R : Type u} [CommRing R]
    [Algebra k R] (M : Submonoid R) (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A]
    [Algebra k A] [IsScalarTower k R A] (I : Ideal R)
    (h : Algebra.FormallySmooth k (R ⧸ I)) :
    Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap R A) I) := by
  have := h
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M)
      (A ⧸ Ideal.map (algebraMap R A) I) := inferInstance
  have : Algebra.FormallyEtale (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) :=
    Algebra.FormallyEtale.of_isLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M)
  have : IsScalarTower k (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    rw [w717393 I a, w979390 I (algebraMap k R a),
      w717393 (Ideal.map (algebraMap R A) I) a, IsScalarTower.algebraMap_apply k R A]
  exact Algebra.FormallySmooth.comp k (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I)

private theorem w054722 {R L M : Type u} [CommRing R] [CommRing L]
    [CommRing M] [Algebra R L] [Algebra R M] (e : L ≃ₐ[R] M) (J : Ideal R) :
    Ideal.map (algebraMap R M) J
      = Ideal.map e.toAlgHom.toRingHom (Ideal.map (algebraMap R L) J) := by
  rw [Ideal.map_map]
  refine congrArg (fun φ : R →+* M => Ideal.map φ J) ?_
  exact RingHom.ext fun r => (e.commutes r).symm

private theorem w717018 {X : Scheme.{u}} (U : X.Opens)
    (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : U.ι.appLE U ⊤ e = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE U U ⊤ e, Scheme.Opens.topIso_inv]
  refine congrArg (fun h => X.presheaf.map h) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

private theorem w396587 {Y : Scheme.{u}} (J : Ideal Γ(Y, ⊤))
    (hY : IsAffineOpen (⊤ : Y.Opens)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, hY⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have h1 : (homOfLE (le_refl (⊤ : Y.Opens)) : (⊤ : Y.Opens) ⟶ ⊤) = 𝟙 _ := rfl
  rw [h1, op_id, CategoryTheory.Functor.map_id]
  exact Ideal.map_id J

private theorem w022465 (k : Type u) [Field k] (m : ℕ) :
    w253563 k m =
      MvPolynomial.eval₂Hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (w382548 k m).appTop).hom)
        (fun i : ULift.{u} (Fin m) => AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
  show ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom = _
  rw [AffineSpace.SpecIso_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    CommRingCat.hom_ofHom]

private theorem w569652 (k : Type u) [Field k] (m : ℕ) (i : ULift.{u} (Fin m)) :
    w253563 k m (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [w022465, MvPolynomial.eval₂Hom_X']

private theorem w618432 (k : Type u) [Field k] (m : ℕ) (b : k) :
    w253563 k m (MvPolynomial.C b) =
      (w382548 k m).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom b) := by
  rw [w022465, MvPolynomial.eval₂Hom_C]
  rfl

private def w695875 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k ≃+* Γ(w517865 k m, ⊤) where
  toFun := w253563 k m
  invFun := fun z =>
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom.hom
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop.hom z)
  left_inv := by
    intro x
    have e : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp,
        Iso.inv_hom_id]
    exact congrArg
      (fun φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ⟶
        CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) => φ.hom x) e
  right_inv := by
    intro z
    have e : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop ≫
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop = 𝟙 _ := by
      rw [Iso.hom_inv_id, Category.id_comp, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
        Scheme.Hom.id_appTop]
    exact congrArg
      (fun φ : Γ(w517865 k m, ⊤) ⟶ Γ(w517865 k m, ⊤) => φ.hom z) e
  map_mul' := (w253563 k m).map_mul
  map_add' := (w253563 k m).map_add

theorem w806843 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (a : k) :
    w966520 k p U a =
      (p.appLE ⊤ U (w270770 k p U)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a) := by
  rw [w050466]
  rfl

private theorem w702434 (k : Type u) [CommRing k] {X W : Scheme.{u}}
    (f : W ⟶ X) (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    p.appLE ⊤ U (w270770 k p U) ≫ f.app U
      = (f ≫ p).appLE ⊤ (f ⁻¹ᵁ U) (w270770 k (f ≫ p) (f ⁻¹ᵁ U)) := by
  have hn := f.c.naturality (homOfLE (w270770 k p U)).op
  show (p.app ⊤ ≫ X.presheaf.map (homOfLE (w270770 k p U)).op) ≫ f.app U
      = (f ≫ p).app ⊤ ≫ W.presheaf.map (homOfLE (w270770 k (f ≫ p) (f ⁻¹ᵁ U))).op
  rw [Category.assoc]
  exact congrArg (fun t => p.app ⊤ ≫ t) hn

private theorem w046777 (k : Type u) [CommRing k] {X W : Scheme.{u}}
    (f : W ⟶ X) (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (a : k) :
    (f.app U).hom (w966520 k p U a)
      = w966520 k (f ≫ p) (f ⁻¹ᵁ U) a := by
  rw [w806843, w806843]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(W, f ⁻¹ᵁ U) =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) (w702434 k f p U)

theorem w438598 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (g : Γ(X, U))
    (hg : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen g := by
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.fromSpec ⁻¹ᵁ (X.basicOpen g) = PrimeSpectrum.basicOpen g :=
    hU.fromSpec_preimage_basicOpen g
  have h3 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ (X.basicOpen g) := by
    rw [h2]
    exact (PrimeSpectrum.mem_basicOpen g _).mpr hg
  have h4 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen g := h3
  rwa [h1] at h4

theorem w644406 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (w859824 : x ∈ Z.support) :
    Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h : x ∈ X.zeroLocus (↑(Z.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem (I := Z) (U := ⟨U, hU⟩) hx).mp w859824
  intro f hf
  by_contra hfp
  have hx' : x ∈ X.basicOpen f := w438598 hU hx f hfp
  rw [Scheme.mem_zeroLocus_iff] at h
  exact h f hf hx'

theorem w171447 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : w624375 p U m) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m)))) :
    w360251 Z U = c.w230504 S := by
  have : IsAffine U.toScheme := hU
  have hTop : IsAffineOpen (⊤ : U.toScheme.Opens) := isAffineOpen_top U.toScheme
  have e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have w511025 : (U.topIso.inv.hom) '' (c.v724479 '' (S : Set (Fin m)))
      = (c.map.appTop.hom) ''
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m))) := by
    rw [Set.image_image, Set.image_image]
    refine congrArg (fun g : Fin m → Γ(U.toScheme, ⊤) => g '' (S : Set (Fin m))) ?_
    funext j
    rw [w624375.w581783]
    exact Iso.hom_inv_id_apply U.topIso _
  rw [w830706, c.w165618, w583822]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.w513275 Z U.ι ⟨U, hU⟩ ⟨⊤, hTop⟩ e,
    Scheme.IdealSheafData.w784848, w396587, h,
    w717018, Ideal.map_span, Ideal.map_span]
  exact congrArg Ideal.span w511025

theorem w076996 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (y : ULift.{u} (Fin m) → Γ(X, U))
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U))
    (hC : ∀ a : k, f (MvPolynomial.C a) = w966520 k p U a)
    (hX : ∀ i : ULift.{u} (Fin m), f (MvPolynomial.X i) = y i)
    (hf : f.Etale) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))) := by
  have : IsAffine U.toScheme := hU
  have w926855 : RingHom.RespectsIso @RingHom.Etale :=
    (AlgebraicGeometry.HasRingHomProperty.isLocal_ringHomProperty
      (P := @AlgebraicGeometry.Etale)).respectsIso
  have w257393 : AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i)) ≫
      w382548 k m = U.ι ≫ p := by simp
  have e1 : (w382548 k m).appTop ≫
      (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop
        = (U.ι ≫ p).appTop := by
    rw [← Scheme.Hom.comp_appTop, w257393]
  have e2 : p.appLE ⊤ U (w270770 k p U) ≫ U.topIso.inv = (U.ι ≫ p).appTop :=
    w081069 p U (w270770 k p U)
  have key : ((AffineSpace.homOfVector (U.ι ≫ p)
        (fun i => U.topIso.inv.hom (y i))).appTop.hom).comp (w253563 k m)
      = (U.topIso.inv.hom).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro b
      show (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
          (w253563 k m (MvPolynomial.C b))
          = U.topIso.inv.hom (f (MvPolynomial.C b))
      rw [w618432, hC, w806843]
      exact congrArg (fun φ : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(U.toScheme, ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom b)) (e1.trans e2.symm)
    · intro i
      show (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
          (w253563 k m (MvPolynomial.X i))
          = U.topIso.inv.hom (f (MvPolynomial.X i))
      rw [w569652, hX]
      exact AffineSpace.homOfVector_appTop_coord (U.ι ≫ p)
        (fun i => U.topIso.inv.hom (y i)) i
  have hA : (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
      = ((U.topIso.inv.hom).comp f).comp (w695875 k m).symm.toRingHom := by
    refine RingHom.ext fun z => ?_
    have h1 := DFunLike.congr_fun key ((w695875 k m).symm z)
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [show w253563 k m ((w695875 k m).symm z) = z from
      (w695875 k m).apply_symm_apply z] at h1
    exact h1
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Etale), hA]
  exact w926855.right _ (w695875 k m).symm
    (w926855.left f U.topIso.commRingCatIsoToRingEquiv.symm hf)

theorem w290603 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (y : ULift.{u} (Fin m) → Γ(X, U))
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U))
    (hC : ∀ a : k, f (MvPolynomial.C a) = w966520 k p U a)
    (hX : ∀ i : ULift.{u} (Fin m), f (MvPolynomial.X i) = y i)
    (hf : f.Etale) :
    ∃ c : w624375 p U m, ∀ j : Fin m, c.v724479 j = y (ULift.up j) := by
  refine ⟨w624375.w430494 p U (fun i => U.topIso.inv.hom (y i))
      (w076996 p hU y f hC hX hf), fun j => ?_⟩
  rw [w624375.w581783, w624375.w462867, AffineSpace.homOfVector_appTop_coord]
  exact Iso.inv_hom_id_apply U.topIso (y (ULift.up j))

theorem w418315 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (m : ℕ) (c : w624375 p U m) (S : Finset (Fin m)),
      x ∈ U ∧ Z.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m))) := by
  obtain ⟨U₀, m, w609518, hU₀, ⟨c⟩⟩ := w313078 p x
  let _ : Algebra k Γ(X, U₀) := w574930 k p U₀
  have hk : (algebraMap k Γ(X, U₀)) = w966520 k p U₀ :=
    w689981 k p U₀
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) := c.v648322
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) :=
    c.w808649 hU₀
  have : IsNoetherianRing Γ(X, U₀) := w411460 k p ⟨U₀, hU₀⟩ hk
  have : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let P : PrimeSpectrum Γ(X, U₀) := hU₀.primeIdealOf ⟨x, w609518⟩
  have hIq : Z.ideal ⟨U₀, hU₀⟩ ≤ P.asIdeal := w644406 Z hU₀ w609518 hx
  have : IsNoetherianRing (Localization.AtPrime P.asIdeal) :=
    IsLocalization.isNoetherianRing P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) inferInstance
  have w440107 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U₀) := w044898 Z hU₀
  let _ : Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    w574930 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀)
  have : Algebra.FormallySmooth k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    w175508 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀) w440107
      (w689981 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀))
  have w441061 : RingHom.ker (Z.subschemeι.app U₀).hom = Z.ideal ⟨U₀, hU₀⟩ :=
    Z.ker_subschemeι_app ⟨U₀, hU₀⟩
  have hsurj : Function.Surjective ⇑((Z.subschemeι.app U₀).hom) :=
    Z.subschemeι_app_surjective ⟨U₀, hU₀⟩
  let Φ : Γ(X, U₀) →ₐ[k] Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    { (Z.subschemeι.app U₀).hom with
      commutes' := fun a => w046777 k Z.subschemeι p U₀ a }
  have w785019 : Function.Surjective ⇑Φ := hsurj
  have w427635 : RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀))
      = Z.ideal ⟨U₀, hU₀⟩ := w441061
  have w596599 : Algebra.FormallySmooth k (Γ(X, U₀) ⧸ Z.ideal ⟨U₀, hU₀⟩) := by
    have e1 : (Γ(X, U₀) ⧸ Z.ideal ⟨U₀, hU₀⟩) ≃ₐ[k]
        (Γ(X, U₀) ⧸ RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀))) :=
      Ideal.quotientEquivAlgOfEq k w427635.symm
    have e2 : (Γ(X, U₀) ⧸ RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀)))
        ≃ₐ[k] Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
      Ideal.quotientKerAlgEquivOfSurjective w785019
    exact Algebra.FormallySmooth.of_equiv (e1.trans e2).symm
  have : Algebra.FormallySmooth k
      ((Localization.AtPrime P.asIdeal) ⧸
        Ideal.map (algebraMap Γ(X, U₀) (Localization.AtPrime P.asIdeal))
          (Z.ideal ⟨U₀, hU₀⟩)) :=
    w258361 k P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) (Z.ideal ⟨U₀, hU₀⟩) w596599
  obtain ⟨g, w, T, hgq, hwI, w089094, w160903, hfe⟩ :=
    w165449.w693646 k (ULift.{u} (Fin m)) Γ(X, U₀)
      (Z.ideal ⟨U₀, hU₀⟩) P.asIdeal (Localization.AtPrime P.asIdeal) hIq
  have hxU : x ∈ X.basicOpen g := w438598 hU₀ w609518 g hgq
  let _ : Algebra k Γ(X, X.basicOpen g) := w574930 k p (X.basicOpen g)
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) (Localization.Away g) :=
    RingHom.toAlgebra (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) (Localization.Away g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) (Localization.Away g) (w j)))
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) (Localization.Away g) := hfe
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    RingHom.toAlgebra (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU₀.isLocalization_basicOpen g
  let e : Localization.Away g ≃ₐ[Γ(X, U₀)] Γ(X, X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(X, X.basicOpen g)
  have hcomm : (e.toAlgHom.toRingHom).comp
      (MvPolynomial.eval₂Hom
        ((algebraMap Γ(X, U₀) (Localization.Away g)).comp (algebraMap k Γ(X, U₀)))
        (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) (Localization.Away g) (w j)))
      = MvPolynomial.eval₂Hom
        ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
        (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact e.commutes _
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact e.commutes _
  let E : Localization.Away g ≃ₐ[MvPolynomial (ULift.{u} (Fin m)) k] Γ(X, X.basicOpen g) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv)
      (fun z => congrArg
        (fun φ : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, X.basicOpen g) => φ z) hcomm)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    Algebra.FormallyEtale.of_equiv E
  have : Algebra.FiniteType k Γ(X, X.basicOpen g) :=
    w412923 k p ⟨X.basicOpen g, hU₀.basicOpen g⟩
      (w689981 k p (X.basicOpen g))
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    have h1 : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)
        (algebraMap k (MvPolynomial (ULift.{u} (Fin m)) k) a)
        = algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (algebraMap k Γ(X, U₀) a) := by
      rw [MvPolynomial.algebraMap_eq]
      exact MvPolynomial.eval₂Hom_C _ _ a
    rw [h1]
    exact (w397973 k p (X.basicOpen_le g) a).symm
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(X, X.basicOpen g) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) := by
    constructor <;> infer_instance
  have hC : ∀ a : k, (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
        (MvPolynomial.C a) = w966520 k p (X.basicOpen g) a := by
    intro a
    rw [MvPolynomial.eval₂Hom_C]
    exact w397973 k p (X.basicOpen_le g) a
  have hX : ∀ i : ULift.{u} (Fin m), (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
        (MvPolynomial.X i) = algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i) :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ i
  have hf : (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) =>
        algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j))).Etale :=
    ‹Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)›
  obtain ⟨c', hc'⟩ := w290603 p (hU₀.basicOpen g)
    (fun i : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i))
    (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
    hC hX hf
  refine ⟨X.basicOpen g, hU₀.basicOpen g, m, c', T.image ULift.down, hxU, ?_⟩
  have w428092 : Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)) (Z.ideal ⟨U₀, hU₀⟩)
      = Z.ideal ⟨X.basicOpen g, hU₀.basicOpen g⟩ := Z.map_ideal_basicOpen ⟨U₀, hU₀⟩ g
  have w208364 : Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g))
        (Ideal.span (w '' (↑T : Set (ULift.{u} (Fin m)))))
      = Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)) (Z.ideal ⟨U₀, hU₀⟩) := by
    rw [w054722 e, w054722 e, w089094]
  have w420634 : ((T.image ULift.down : Finset (Fin m)) : Set (Fin m))
      = ULift.down '' (↑T : Set (ULift.{u} (Fin m))) := Finset.coe_image
  have w102701 : (fun i : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i))
      = c'.v724479 ∘ ULift.down := by
    funext i
    show algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i) = c'.v724479 i.down
    rw [hc' i.down]
  rw [← w428092, ← w208364, Ideal.map_span]
  refine congrArg Ideal.span ?_
  rw [Set.image_image, w420634, ← Set.image_comp]
  exact congrArg (fun h : ULift.{u} (Fin m) → Γ(X, X.basicOpen g) =>
    h '' (↑T : Set (ULift.{u} (Fin m)))) w102701

theorem w089691 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z : X.IdealSheafData) [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (x : X)
    (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : w624375 p U m) (S : Finset (Fin m)),
      x ∈ U ∧ IsAffineOpen U ∧ w360251 Z U = c.w230504 S := by
  obtain ⟨U, hU, m, c, S, hxU, w477261⟩ := w418315 p Z x hx
  exact ⟨U, m, c, S, hxU, hU, w171447 hU c Z S w477261⟩

theorem w295474 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] :
    w537593 p Z [] := by
  unfold w537593
  intro x hx
  obtain ⟨U, m, c, S, hxU, hU, hres⟩ := w089691 p Z x hx
  refine ⟨U, hxU, m, c, fun _ => none, S, ?_, ?_, ?_, hres⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

end w947660
