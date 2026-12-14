import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M91027
import R.M10244
import R.M51575
import R.M14553
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w035981 {S X : Scheme.{u}} (f : S ⟶ X) (Z : S.IdealSheafData) :
    w896909 f Z = Scheme.Hom.ker (Z.subschemeι ≫ f) :=
  rfl

theorem w199993 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(w896909 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) := by
  have hqc : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ ι) := inferInstance
  have w005232 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι
  have hrange : Set.range ⇑Z.subschemeι = (↑Z.support : Set ↥S) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι Z
  have hcomp : Set.range ⇑(Z.subschemeι ≫ ι) = ⇑ι '' (↑Z.support : Set ↥S) := by
    rw [← hrange]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⇑Z.subschemeι y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  have hclosed : IsClosed (⇑ι '' (↑Z.support : Set ↥S)) :=
    w005232.isClosedMap _ Z.support.2
  have hsup : (↑(AlgebraicGeometry.Scheme.Hom.ker (Z.subschemeι ≫ ι)).support : Set ↥X)
      = closure (Set.range ⇑(Z.subschemeι ≫ ι)) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
  rw [w035981, hsup, hcomp, hclosed.closure_eq]

private theorem w442251 {W X : Scheme.{u}} (g : W ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ e : W ≅ (Scheme.Hom.ker g).subscheme,
      e.hom ≫ (Scheme.Hom.ker g).subschemeι = g :=
  ⟨asIso (Scheme.Hom.toImage g), Scheme.Hom.toImage_imageι g⟩

private theorem w235569 {A A' B : Scheme.{u}} (e : A ≅ A') (p : A' ⟶ B)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ p)) : AlgebraicGeometry.Smooth p := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ p) := h
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ p) := inferInstance
  simpa using h2

theorem w883135 {S X B : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) (f : X ⟶ B)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ ι ≫ f)) :
    AlgebraicGeometry.Smooth ((w896909 ι Z).subschemeι ≫ f) := by
  have : AlgebraicGeometry.IsClosedImmersion (Z.subschemeι ≫ ι) := inferInstance
  obtain ⟨e, he⟩ := w442251 (Z.subschemeι ≫ ι)
  rw [w035981 ι Z]
  refine w235569 e _ ?_
  rw [← Category.assoc, he, Category.assoc]
  exact h

namespace w389887

theorem w535508 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (w512847 : w718279 (CategoryStruct.id X) Z) (d : w389887 X) :
    (w389887.w705578 Z w512847 d).proj 0 = CategoryStruct.id X := by
  rw [w389887.v161519, w389887.w879913, CategoryTheory.Iso.refl_hom]

theorem w643841 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (w512847 : w718279 (CategoryStruct.id X) Z) (d : w389887 X) (t : ℕ) :
    (w389887.w705578 Z w512847 d).proj (t + 1) = d.proj t := by
  induction t with
  | zero =>
    have e1 : (w389887.w705578 Z w512847 d).proj (0 + 1)
        = (w389887.w705578 Z w512847 d).map 0 ≫ (w389887.w705578 Z w512847 d).proj 0 :=
      w389887.w375097 (w389887.w705578 Z w512847 d) 0
    have e2 : (w389887.w705578 Z w512847 d).proj 0 = (w389887.w705578 Z w512847 d).isoZero.hom :=
      w389887.v161519 (w389887.w705578 Z w512847 d)
    have w694113 : (w389887.w705578 Z w512847 d).isoZero = Iso.refl X :=
      w389887.w879913 Z w512847 d
    have w033666 : (w389887.w705578 Z w512847 d).map 0 = d.isoZero.hom :=
      w389887.w991095 Z w512847 d
    have w574061 : d.proj 0 = d.isoZero.hom := w389887.v161519 d
    rw [e1, e2, w694113, w033666, w574061]
    exact Category.comp_id _
  | succ n ih =>
    have e1 : (w389887.w705578 Z w512847 d).proj (n + 1 + 1)
        = (w389887.w705578 Z w512847 d).map (n + 1) ≫ (w389887.w705578 Z w512847 d).proj (n + 1) :=
      w389887.w375097 (w389887.w705578 Z w512847 d) (n + 1)
    have e2 : (w389887.w705578 Z w512847 d).map (n + 1) = d.map n :=
      w389887.w492542 Z w512847 d n
    rw [e1, e2, ih]
    exact (w389887.w375097 d n).symm

theorem w754226 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (w512847 : w718279 (CategoryStruct.id X) Z) (d : w389887 X)
    (I I₁ : X.IdealSheafData) (m : ℕ)
    (h1 : (w389887.w705578 Z w512847 d).w152738 I m 1 = I₁.comap d.isoZero.hom) (t : ℕ) :
    (w389887.w705578 Z w512847 d).w152738 I m (t + 1) = d.w152738 I₁ m t := by
  induction t with
  | zero => exact h1.trans (d.w987355 I₁ m).symm
  | succ n ih =>
    rewrite [w389887.w865336 (w389887.w705578 Z w512847 d) I m (n + 1),
      w389887.w865336 d I₁ m n, ih,
      w389887.w492542 Z w512847 d n, w389887.w004547 Z w512847 d n]
    rfl

theorem w280985 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (w512847 : w718279 (CategoryStruct.id X) Z) (d : w389887 X)
    (E E₁ : List X.IdealSheafData)
    (h1 : (w389887.w705578 Z w512847 d).w512112 E 1
      = List.map (fun D => D.comap d.isoZero.hom) E₁) (t : ℕ) :
    (w389887.w705578 Z w512847 d).w512112 E (t + 1) = d.w512112 E₁ t := by
  induction t with
  | zero =>
      rw [w389887.w388749]
      exact h1
  | succ n ih =>
      rw [w389887.w107889 (w389887.w705578 Z w512847 d) E (n + 1),
        w389887.w107889 d E₁ n, ih, w389887.w492542 Z w512847 d n,
        w389887.w004547 Z w512847 d n]
      all_goals rfl

end w389887

namespace w027093

theorem w865422 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Smooth
      (((w663906 hres hno T j hj I₀ E₀ s hpr).center t).subschemeι ≫
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900)) := by
  have w387345 := s.w402044 t ht
  have w246726 := w081321 hres hno T j hj I₀ E₀ s hpr t
  have h2 : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900)
      = s.w011900 t ≫ (w714788 T j hj I₀ E₀ ≫ T.w011900) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg
          (fun g : ((w519411.w673309 s).obj t ⟶ T.scheme) => g ≫ T.w011900)
          w246726).trans (Category.assoc _ _ _))
  have key : AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫
      (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
        ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900))) :=
    Eq.mpr
      (congrArg
        (fun g : ((w519411.w673309 s).obj t ⟶ Spec (CommRingCat.of T.base)) =>
          AlgebraicGeometry.Smooth ((s.center t).subschemeι ≫ g)) h2)
      w387345
  exact Eq.mpr
    (congrArg
      (fun Z : ((w663906 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData =>
        AlgebraicGeometry.Smooth (Z.subschemeι ≫
          ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900)))
      (w800443 hres hno T j hj I₀ E₀ s hpr t))
    (w883135 (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.w011900) key)

theorem w774706 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (t : ℕ) :
    (↑((w663906 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((w663906 hres hno T j hj I₀ E₀ s hpr).obj t)) =
      ⇑(w217601 hres hno T j hj I₀ E₀ s hpr t) ''
        (↑((w519411.w673309 s).center t).support :
          Set ↥((w519411.w673309 s).obj t)) := by
  have h1 : (w663906 hres hno T j hj I₀ E₀ s hpr).center t =
      w896909 (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t) :=
    w800443 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (w519411.w673309 s).center t = s.center t :=
    w519411.w683304 s t
  rw [h1, h2]
  exact w199993
    (w217601 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

end w027093

end w947660
