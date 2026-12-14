import Mathlib
import R.M20593
import R.M75419
import R.M21950
import R.M41228
import R.M94334
import R.M25534
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

private theorem w180669 {X : Scheme.{u}} [IsAffine X] (I : X.IdealSheafData) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I.ideal ⟨⊤, isAffineOpen_top X⟩) = I :=
  Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem w649436 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal ↑A) :
    Ideal.map (CommRingCat.Hom.hom e.inv) (Ideal.map (CommRingCat.Hom.hom e.hom) K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

private theorem w360528 (A : Type u) [CommRing A]
    [IsNoetherianRing A] (I : (Spec (CommRingCat.of A)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of A)),
      w718279 π I ∧ AlgebraicGeometry.IsProper π := by
  obtain ⟨J, w513829⟩ : ∃ J : Ideal A, w947660.w907316 J = I := by
    refine ⟨Ideal.map (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
      (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩), ?_⟩
    rw [w947660.w800000, w649436 (Scheme.ΓSpecIso (CommRingCat.of A))]
    exact w180669 I
  refine ⟨w947660.w446770 J, w947660.w269420.w198080 J, ?_,
    w947660.w124489 J⟩
  rw [← w513829]
  exact w947660.w554761 J

theorem w850449 (R : CommRingCat.{u}) [IsNoetherianRing ↑R]
    (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), w718279 π I ∧ AlgebraicGeometry.IsProper π :=
  w360528 (↑R) I

theorem w742625 {Y B : Scheme.{u}} [IsAffine Y]
    [IsNoetherianRing Γ(Y, ⊤)] (J : Y.IdealSheafData) {p : B ⟶ Y} (h : w718279 p J) :
    AlgebraicGeometry.IsProper p := by
  obtain ⟨Y', π, hπ, w240785⟩ :=
    w850449 Γ(Y, ⊤) (J.comap Y.isoSpec.inv)
  have hq : w718279 (p ≫ Y.isoSpec.hom) (J.comap Y.isoSpec.inv) := h.w422895 Y.isoSpec
  obtain ⟨b, hb⟩ := hπ.v768555 (p ≫ Y.isoSpec.hom) hq.1
  obtain ⟨a, ha⟩ := hq.v768555 π hπ.1
  have hab : a ≫ b = 𝟙 Y' := by
    refine hπ.v253560 hπ.1 ?_ ?_
    · rw [Category.assoc, hb, ha]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 B := by
    refine hq.v253560 hq.1 ?_ ?_
    · rw [Category.assoc, ha, hb]
    · rw [Category.id_comp]
  have : IsIso b := ⟨a, hba, hab⟩
  have : AlgebraicGeometry.IsProper π := w240785
  have hp : b ≫ π ≫ Y.isoSpec.inv = p := by
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hp]
  infer_instance

private theorem w429414 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (h : AlgebraicGeometry.IsProper (pullback.snd f U.ι)) :
    AlgebraicGeometry.IsProper (AlgebraicGeometry.morphismRestrict f U) := by
  have key : (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
      AlgebraicGeometry.morphismRestrict f U = pullback.snd f U.ι := by
    simp [AlgebraicGeometry.morphismRestrict]
  have h2 : AlgebraicGeometry.IsProper
      ((AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom ≫
        AlgebraicGeometry.morphismRestrict f U) := by
    rw [key]; exact h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.IsProper)
    (AlgebraicGeometry.pullbackRestrictIsoRestrict f U).hom
    (AlgebraicGeometry.morphismRestrict f U)).mp h2

private theorem w550025 {X : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (U : X.affineOpens) :
    IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := by
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv ((U : X.Opens).topIso)).symm

theorem w970243 : w112257.{u} := by
  intro X X' hX π Z w512847
  have := hX
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @AlgebraicGeometry.IsProper)
    (fun U : X.affineOpens => (U : X.Opens)) (AlgebraicGeometry.iSup_affineOpens_eq_top X) ?_
  intro U
  have : AlgebraicGeometry.IsAffine (U : X.Opens).toScheme := U.2
  have : IsNoetherianRing Γ((U : X.Opens).toScheme, ⊤) := w550025 U
  exact w429414 π (U : X.Opens)
    (w742625 (Z.comap (U : X.Opens).ι)
      (w512847.v893661 (U : X.Opens).ι))

theorem w262395 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) : AlgebraicGeometry.IsProper π :=
  w970243 X X' π I h

theorem w776847 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) : AlgebraicGeometry.LocallyOfFiniteType π := by
  have := w262395 h
  infer_instance

theorem w045208 {X X' : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) : AlgebraicGeometry.QuasiCompact π := by
  have := w262395 h
  infer_instance

end w947660
