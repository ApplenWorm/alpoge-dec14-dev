import Mathlib
import R.M20593
import R.M92452
import R.M25636
import R.M17658
import R.M27649

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace w947660

universe u

variable {R : Type u} [CommRing R]

def w907316 (I : Ideal R) : (Spec (CommRingCat.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)

theorem w800000 (I : Ideal R) :
    w907316 I =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I) := rfl

theorem w700563 (I : Ideal R) :
    (w907316 I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I :=
  Scheme.IdealSheafData.w396587 _

def w973495 (I : Ideal R) (a : ↥I) :
    CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I a)) ≅
      Γ(w446770 I, w091311 I a ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso
      (CommRingCat.of (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).symm ≪≫
    ((w091311 I a).appIso ⊤).symm

theorem w799369 (I : Ideal R) (a : ↥I) :
    (w973495 I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv ≫
        ((w091311 I a).appIso ⊤).inv := rfl

theorem w021898 (I : Ideal R) (a : ↥I)
    (x : HomogeneousLocalization.Away (w329218 I) (w288251 I a)) :
    (w973495 I a).hom.hom x =
      ((w091311 I a).appIso ⊤).inv.hom
        ((Scheme.ΓSpecIso
            (CommRingCat.of
              (HomogeneousLocalization.Away (w329218 I) (w288251 I a)))).inv.hom x) := rfl

private theorem w708572 {Z : Scheme.{u}} {A : CommRingCat.{u}} (U : Z.Opens) (hU : U = ⊤)
    (φ : A ⟶ Γ(Z, U)) (h : (⊤ : Z.Opens) ≤ U) (ψ : A ⟶ Γ(Z, (⊤ : Z.Opens)))
    (hφ : HEq φ ψ) : φ ≫ Z.presheaf.map (homOfLE h).op = ψ := by
  subst hU
  obtain rfl : φ = ψ := eq_of_heq hφ
  rw [show (homOfLE h : (⊤ : Z.Opens) ⟶ ⊤) = 𝟙 (⊤ : Z.Opens) from rfl]
  simp

private theorem w632490 {Z S : Scheme.{u}} (f : Z ⟶ S)
    (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens)) : f.appLE ⊤ ⊤ h = f.appTop :=
  w708572 (f ⁻¹ᵁ (⊤ : S.Opens)) (le_antisymm le_top h) (f.app ⊤) h f.appTop HEq.rfl

private theorem w870864 {Z X S : Scheme.{u}} (g : Z ⟶ X)
    [IsOpenImmersion g] (p : X ⟶ S)
    (e : (g ''ᵁ (⊤ : Z.Opens)) ≤ p ⁻¹ᵁ (⊤ : S.Opens)) :
    p.appLE ⊤ (g ''ᵁ ⊤) e ≫ (g.appIso ⊤).hom = (g ≫ p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  exact w632490 (g ≫ p) _

theorem w632643 (I : Ideal R) (a : ↥I) :
    CommRingCat.ofHom (w501774 I a) ≫ (w973495 I a).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (w269420.w198080 I).appLE ⊤ (w091311 I a ''ᵁ ⊤)
          (le_top.trans_eq (Scheme.Hom.preimage_top (w269420.w198080 I)).symm) := by
  rw [w799369, ← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    w870864, w172049, w554982]
  exact Scheme.ΓSpecIso_inv_naturality _

theorem w379346 (I : Ideal R) (a : ↥I)
    (hW : IsAffineOpen (w091311 I a ''ᵁ ⊤)) :
    ((w907316 I).comap (w269420.w198080 I)).ideal ⟨_, hW⟩ =
      Ideal.span {(w973495 I a).hom.hom (w501774 I a (a : R))} := by
  have hcomp := congrArg CommRingCat.Hom.hom (w632643 I a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  have key : Ideal.map ((w269420.w198080 I).appLE ⊤ (w091311 I a ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (w269420.w198080 I)).symm)).hom
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I)
      = Ideal.span {(w973495 I a).hom.hom (w501774 I a (a : R))} := by
    rw [Ideal.map_map, ← hcomp, ← Ideal.map_map, w225519, Ideal.map_span,
      Set.image_singleton]
  rw [Scheme.IdealSheafData.w513275 (w907316 I) (w269420.w198080 I)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (w269420.w198080 I)).symm)]
  rw [w700563]
  exact key

theorem w111048 (I : Ideal R) :
    w700544 ((w907316 I).comap (w269420.w198080 I)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥I, x ∈ Set.range (w091311 I a).base :=
    ⟨(w199124 I).idx x, (w199124 I).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (w329218 I) (w288251 I a))))).image_of_isOpenImmersion
      (w091311 I a)
  refine ⟨⟨_, hW⟩, (w973495 I a).hom.hom (w501774 I a (a : R)), ?_, ?_,
    w379346 I a hW⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact w083687 (w973495 I a) (w556572 I a)

end w947660
