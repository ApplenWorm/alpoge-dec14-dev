import Mathlib
import R.M20593
import R.M21950
import R.M92452
import R.M41228
import R.M94334
import R.M25636
import R.M00076
import R.M68617
import R.M97060
import R.M17658
import R.M27649

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

universe u

def w124709 (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem w087018 {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ w124709.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem w216932 {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ w124709.{u} m S ↔ j ∈ S :=
  w087018 S _

theorem w781458 {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ w124709.{u} m S :=
  (w087018 S _).mpr hj

theorem w280102 {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ w124709.{u} m S) : x.down ∈ S :=
  (w087018 S x).mp hx

abbrev w102253 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  w230504 k (w124709.{u} m S)

def w189502 (k : Type u) [Field k] (m : ℕ) :
    w517865 k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem w711238 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem w354907 {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem w880684 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (w189502 k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem w047341 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (w189502 k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← w880684 k m j, ← w711238, Iso.hom_inv_id]
  simp

private theorem w851281 (k : Type u) [Field k] (m : ℕ) :
    (w189502 k m).inv ≫ w382548 k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [w189502, w382548]

abbrev w334498 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  w446770 (w102253 k m S)

def w960242 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    w334498 k m S ⟶ w517865 k m :=
  w269420.w198080 (w102253 k m S) ≫ (w189502 k m).inv

private theorem w149682 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (w907316 (w102253 k m S)).comap (w189502 k m).hom
      = w774289 k m S := by
  have : IsAffine (w517865 k m) := inferInstance
  have w181343 : ((w189502 k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(w124709.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (w280102 (Finset.mem_coe.mp hj)),
        (w047341 k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (w781458 (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact w047341 k m (ULift.up i)
  have hI : (w102253 k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(w124709.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    w462432 k (w124709.{u} m S)
  rw [w800000, Scheme.IdealSheafData.w062150, w583822, hI,
    Ideal.map_span, Ideal.map_span, w181343]

theorem w350378 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    w718279 (w960242 k m S) (w774289 k m S) := by
  rw [← w149682 k m S]
  exact (w554761 (w102253 k m S)).w422895
    (w189502 k m).symm

abbrev w151606 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(w102253 k m S) :=
  w097826 k (w124709.{u} m S) (ULift.up s) (w781458 hs)

abbrev w837537 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (w329218 (w102253 k m S))
    (w288251 (w102253 k m S) (w151606 k m S s hs))

def w637690 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    w837537 k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @w528147 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (w124709.{u} m S) (ULift.up s)
    (w781458 hs)

def w664249 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (w837537 k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (w637690 k m S s hs).toCommRingCatIso

def w055208 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (w837537 k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (w664249 k m S s hs).inv
  inv := Spec.map (w664249 k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def w491791 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (w837537 k m S s hs)) ≅ w517865 k m :=
  w055208 k m S s hs ≪≫ (w189502 k m).symm

def w679210 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (w837537 k m S s hs)) ⟶ w334498 k m S :=
  w091311 (w102253 k m S) (w151606 k m S s hs)

instance w552685 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (w679210 k m S s hs) :=
  w193477 (w102253 k m S) (w151606 k m S s hs)

private def v312410 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @w193775 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (w124709.{u} m S) (ULift.up s)

private theorem w338962 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (v312410 k m S s).toRingHom)
        ≫ (w189502 k m).inv
      = (w189502 k m).inv ≫ w679471 k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (v312410 k m S s).toRingHom)
          ≫ (w189502 k m).inv) ≫ w382548 k m
      = ((w189502 k m).inv ≫ w679471 k m S s) ≫ w382548 k m
    rw [Category.assoc, Category.assoc, w679703, w851281,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [v312410]
  · intro i
    show (Spec.map (CommRingCat.ofHom (v312410 k m S s).toRingHom)
          ≫ (w189502 k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((w189502 k m).inv ≫ w679471 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [w711238, w711238, w880684,
      w354907, w228499]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, w880684, w880684]
      simp [v312410, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, w880684]
      simp [v312410, ULift.ext_iff, hc]

theorem w587875 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    w679210 k m S s hs ≫ w960242 k m S =
      (w491791 k m S s hs).hom ≫ w679471 k m S s := by
  have hcomp : (w637690 k m S s hs).symm.toRingHom.comp
      (v312410 k m S s).toRingHom
      = w501774 (w102253 k m S) (w151606 k m S s hs) :=
    @w477919 k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (w124709.{u} m S) (ULift.up s) (w781458 hs)
  have w633072 : CommRingCat.ofHom (w501774 (w102253 k m S) (w151606 k m S s hs))
      = CommRingCat.ofHom (v312410 k m S s).toRingHom ≫
        CommRingCat.ofHom (w637690 k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show w091311 (w102253 k m S) (w151606 k m S s hs) ≫
      (w269420.w198080 (w102253 k m S) ≫ (w189502 k m).inv)
    = (w491791 k m S s hs).hom ≫ w679471 k m S s
  rw [← Category.assoc, w172049, w554982, w633072,
    Spec.map_comp, Category.assoc, w338962 k m S s, ← Category.assoc]
  rfl

theorem w742995 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (w679210 k m S i.1 i.2))
      = (⊤ : (w334498 k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← w830806 k (w124709.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, w280102 j.2⟩ ?_
  exact le_rfl

end w947660

end
