import P.M00430

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace w136547

lemma w835972 {E S : Type} [Field E] [CommRing S] [Nontrivial S] (f : E →+* S) :
    IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_cases h : a = 0
  · subst h
    simp at ha
  · exact (Ne.isUnit h)

end w136547

theorem w136547 : w425809 := by
  intro X _ E _ i P hP
  have hi : IsLocalHom i := w136547.w835972 i
  set φ := Scheme.stalkClosedPointTo P
  have hloc : IsLocalHom (φ ≫ CommRingCat.ofHom i).hom := by
    rw [CommRingCat.hom_comp]
    exact RingHom.isLocalHom_comp _ _
  have e1 : Spec.map (CommRingCat.ofHom i) ≫ P =
      (SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm
        ⟨P (IsLocalRing.closedPoint _), φ ≫ CommRingCat.ofHom i, hloc⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply, Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have e2 : X.fromSpecStalk (genericPoint X) =
      (SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm
        ⟨genericPoint X, 𝟙 _, by change IsLocalHom (RingHom.id _); infer_instance⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply]
    simp only [Spec.map_id]
    exact (Category.id_comp _).symm
  rw [e1, e2] at hP
  obtain ⟨h, hφ⟩ := SpecToEquivOfLocalRing_eq_iff.mp
    ((SpecToEquivOfLocalRing X (CommRingCat.of X.functionField)).symm.injective hP)
  have key : (X.presheaf.stalkCongr (.of_eq h)).inv ≫ φ ≫ CommRingCat.ofHom i = 𝟙 _ := by
    rw [Iso.inv_comp_eq]
    exact hφ
  intro z
  refine ⟨φ ((X.presheaf.stalkCongr (.of_eq h)).inv z), ?_⟩
  have := congrArg (fun f => f.hom z) key
  simpa using this

end w439130.w611278.w732448
