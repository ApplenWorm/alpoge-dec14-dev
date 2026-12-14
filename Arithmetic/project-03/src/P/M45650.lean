import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w452618

theorem v140125 {k O K : Type} [CommRing k] [CommRing O] [Field K] [Algebra k O] [Algebra k K]
    [Algebra O K] [IsScalarTower k O K] (X : Over (Spec (.of k))) (Q : Spec (.of K) ⟶ X.left)
    (hQ : Q ≫ X.hom = (spec k K).hom) :
    CommSq Q (Spec.map (CommRingCat.ofHom (algebraMap O K))) X.hom (spec k O).hom := by
  refine ⟨?_⟩
  rw [hQ]
  simp only [spec, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

end w452618

theorem w452618 : Lift := by
  intro k O K _ _ _ _ _ _ _ _ _ _ X hX
  have hV : ValuativeCriterion X.hom := by
    rw [IsProper.eq_valuativeCriterion] at hX
    exact hX.1.1.1
  have hl : (w756521 (IsScalarTower.toAlgHom k O K)).left =
      Spec.map (CommRingCat.ofHom (algebraMap O K)) := rfl
  constructor
  · intro P₁ P₂ h
    let S : ValuativeCommSq X.hom :=
      { R := O, K := K, i₁ := (w756521 (IsScalarTower.toAlgHom k O K) ≫ P₁).left,
        i₂ := (spec k O).hom, commSq := w452618.v140125 X _ (Over.w _) }
    have := hV.uniqueness S
    let L₁ : S.commSq.LiftStruct :=
      { l := P₁.left, fac_left := by simp [S, Over.comp_left, hl], fac_right := Over.w P₁ }
    let L₂ : S.commSq.LiftStruct :=
      { l := P₂.left, fac_left := by simp [S, h, Over.comp_left, hl], fac_right := Over.w P₂ }
    have e := congrArg CommSq.LiftStruct.l (Subsingleton.elim L₁ L₂)
    exact Over.OverMorphism.ext e
  · intro Q
    let S : ValuativeCommSq X.hom :=
      { R := O, K := K, i₁ := Q.left, i₂ := (spec k O).hom,
        commSq := w452618.v140125 X _ (Over.w _) }
    obtain ⟨L⟩ := (hV.existence S).exists_lift
    refine ⟨Over.homMk L.l L.fac_right, ?_⟩
    ext1
    simp only [Over.comp_left, Over.homMk_left, hl]
    exact L.fac_left

end w439130.w611278.w732448
