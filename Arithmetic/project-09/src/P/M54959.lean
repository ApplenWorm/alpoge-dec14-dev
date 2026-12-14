import P.M45419

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.w631018

open Scheme.IdealSheafData in
theorem w861997 {A B : Scheme.{0}} [IsAffine A] [IsAffine B]
    (K : B.IdealSheafData) (g : A ⟶ B) :
    (K.comap g).ideal ⟨⊤, isAffineOpen_top A⟩ =
      (K.ideal ⟨⊤, isAffineOpen_top B⟩).map g.appTop.hom := by
  apply le_antisymm
  · set J : A.IdealSheafData :=
      ofIdealTop ((K.ideal ⟨⊤, isAffineOpen_top B⟩).map g.appTop.hom) with w094489
    have w834774 : J.ideal ⟨⊤, isAffineOpen_top A⟩ =
        (K.ideal ⟨⊤, isAffineOpen_top B⟩).map g.appTop.hom :=
      equivOfIsAffine.apply_symm_apply _
    have w513829 : K.comap g ≤ J := by
      rw [← le_map_iff_comap_le]
      apply le_of_isAffine
      rw [ideal_map_of_isAffineHom, ← Ideal.map_le_iff_le_comap]
      exact le_of_eq w834774.symm
    exact (w513829 ⟨⊤, isAffineOpen_top A⟩).trans w834774.le
  · rw [Ideal.map_le_iff_le_comap]
    have h := le_map_comap K g ⟨⊤, isAffineOpen_top B⟩
    rwa [ideal_map_of_isAffineHom] at h

open Scheme.IdealSheafData in
theorem w506925 {X : Scheme.{0}} (J : X.IdealSheafData) (U : X.affineOpens) :
    (J.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = (J.ideal U).map U.1.topIso.inv.hom := by
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  rw [Iso.refl_inv, Scheme.Opens.topIso_inv]
  refine Eq.trans ?_ (map_ideal' J (V := U)
    (U := ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩) _).symm
  ext x
  rfl

theorem w840972 {R S : CommRingCat.{0}} (e : R ≅ S) {a b : Ideal S}
    (h : a.map e.inv.hom = b.map e.inv.hom) : a = b := by
  have key : ∀ c : Ideal S, (c.map e.inv.hom).map e.hom.hom = c := fun c ↦ by
    rw [Ideal.map_map, ← CommRingCat.hom_comp, e.inv_hom_id, CommRingCat.hom_id, Ideal.map_id]
  rw [← key a, ← key b, h]

theorem w007865 {X Y : Scheme.{0}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (U : X.affineOpens) (V : Y.affineOpens) (h : U.1 ≤ f ⁻¹ᵁ V.1) :
    (I.comap f).ideal U = (I.ideal V).map (f.appLE V U h).hom := by
  apply w840972 U.1.topIso
  have hcomp : I.comap (U.1.ι ≫ f) = (I.comap V.1.ι).comap (f.resLE V.1 U.1 h) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]
  rw [← w506925, ← Scheme.IdealSheafData.comap_comp, hcomp,
    w861997, w506925, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

end w439130.w772194.w631018
