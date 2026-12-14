import Mathlib
import R.M92452
import R.M09175
import R.M94334
import R.M25534
import R.M43716
import R.M97060
import R.M83389
import R.M17658
import R.M99909
import R.M10459
import R.M91027
import R.M80040
import R.M17238
import R.M96559
import R.M35643
import R.M19847
import R.M99152
import R.M27649

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660.w929430

private theorem w749486 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem w756551 {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem w802734 {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem v693648 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    w756551 f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.w513275 I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    w802734 J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    w802734 (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, w749486 _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem w962448 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact w947660.w255225 I f

theorem w736438 {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine w947660.w764008 f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : w933046.{u}) (w573381 : T.v225906)

instance w171498 (i : (w461099.w616451 T w573381).idx) :
    IsClosedImmersion (w682550.w355574 T w573381 i) :=
  w947660.w745391
    (fun j : (w461099.w616451 T w573381).idx => w682550.w904524 T w573381 j) i

theorem w405428 (i : (w461099.w616451 T w573381).idx) :
    IsClosedImmersion (w682550.w355574 T w573381 i) :=
  w171498 T w573381 i

theorem w673157 (i : (w461099.w616451 T w573381).idx) :
    QuasiCompact (w682550.w355574 T w573381 i) :=
  w947660.w772308
    (fun j : (w461099.w616451 T w573381).idx => w682550.w904524 T w573381 j) i

instance w411838 (i : (w461099.w616451 T w573381).idx) :
    QuasiCompact (w682550.w355574 T w573381 i) :=
  w673157 T w573381 i

theorem w823438 {i j : (w461099.w616451 T w573381).idx} (hij : i ≠ j)
    (x : ↥(w682550.w904524 T w573381 i)) (y : ↥(w682550.w904524 T w573381 j)) :
    (w682550.w355574 T w573381 i).base x ≠ (w682550.w355574 T w573381 j).base y := by
  exact w947660.w547532
    (fun k : (w461099.w616451 T w573381).idx => w682550.w904524 T w573381 k) hij x y

theorem w606938 (i : (w461099.w616451 T w573381).idx) :
    ((((w461099.w616451 T w573381).w083489 i).subschemeι ≫
        w682550.w355574 T w573381 i).ker).comap (w682550.w355574 T w573381 i) =
      (w461099.w616451 T w573381).w083489 i := by
  exact w962448 (w682550.w355574 T w573381 i) _

theorem w760987 {i j : (w461099.w616451 T w573381).idx} (hij : i ≠ j) :
    ((((w461099.w616451 T w573381).w083489 j).subschemeι ≫
        w682550.w355574 T w573381 j).ker).comap (w682550.w355574 T w573381 i) = ⊤ := by
  exact w736438 (w682550.w355574 T w573381 i) (w682550.w355574 T w573381 j)
    (w823438 T w573381 hij) _

theorem w246348 (i : (w461099.w616451 T w573381).idx) :
    (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) =
      (w461099.w616451 T w573381).w083489 i := by
  have key : (⨅ j : (w461099.w616451 T w573381).idx,
      (((w461099.w616451 T w573381).w083489 j).subschemeι ≫
        w682550.w355574 T w573381 j).ker).comap (w682550.w355574 T w573381 i) =
      (w461099.w616451 T w573381).w083489 i := by
    rw [v693648]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (w606938 T w573381 i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (w606938 T w573381 _).symm
    · rw [w760987 T w573381 h.symm]
      exact le_top
  exact key

theorem w355129 (i : (w461099.w616451 T w573381).idx) :
    w360251 (X := (w461099.w679634 T w573381).scheme)
        (w461099.w347473 T w573381) (w682550.w092397 T w573381 i) =
      ((w461099.w616451 T w573381).w083489 i).comap (w682550.w071428 T w573381 i).inv := by
  rw [w682550.w199820 T w573381 i (w461099.w347473 T w573381)]
  exact congrArg
    (fun J : (w682550.w904524 T w573381 i).IdealSheafData =>
      J.comap (w682550.w071428 T w573381 i).inv)
    (w246348 T w573381 i)

theorem w179154
    [AlgebraicGeometry.LocallyOfFiniteType (w461099.w679634 T w573381).w011900]
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T)) :
    w636910 (w461099.w679634 T w573381).base
      (w461099.w679634 T w573381).w011900 (w461099.w679634 T w573381).ideal
      (w461099.w821039 T) (w461099.w347473 T w573381) :=
  w947660.w759994 T w573381 w926297 (w246348 T w573381)

theorem w862026
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (x : ↥(w461099.w679634 T w573381).scheme) :
    w914489 (w461099.w679634 T w573381).w011900
      [w461099.w347473 T w573381] x :=
  w947660.w274185 T w573381 w926297 (w246348 T w573381) x

theorem w959918
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (w387345 : w208929 (w461099.w679634 T w573381).w011900
      (w461099.w347473 T w573381)) :
    w059955 (w461099.w679634 T w573381).w011900
      [w461099.w347473 T w573381] :=
  w947660.w344590 T w573381 w926297 (w246348 T w573381) w387345

end w947660.w929430

end
