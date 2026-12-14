import P.M80751

namespace w595962

open w807688 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : w870640} {A : w589644 K} {ι : Type} {c : w874488 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

open MonObj in
theorem w504408 {F : Type} [Field F] [IsAlgClosed F] (X : Over (Spec (.of F))) [GrpObj X]
    [LocallyOfFiniteType X.hom] (h : (X.hom.smoothLocus : Set X.left).Nonempty) : Smooth X.hom := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ, ← not_ne_iff,
    ← Set.nonempty_compl]
  intro H
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints H X.hom.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy : y ∈ X.hom.smoothLocus, hyc⟩ :=
    nonempty_inter_closedPoints h X.hom.smoothLocus.2.isLocallyClosed
  let x' : 𝟙_ _ ⟶ X := Over.homMk _ ((pointEquivClosedPoint X.hom).symm ⟨x, hxc⟩).2
  let y' : 𝟙_ _ ⟶ X := Over.homMk _ ((pointEquivClosedPoint X.hom).symm ⟨y, hyc⟩).2
  let α := (GrpObj.mulRight (A := X) x').symm ≪≫ GrpObj.mulRight (A := X) y'
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have ex : x'.left (IsLocalRing.closedPoint F) = x :=
    congrArg Subtype.val ((pointEquivClosedPoint X.hom).apply_symm_apply ⟨x, hxc⟩)
  have w445233 : y'.left (IsLocalRing.closedPoint F) = y :=
    congrArg Subtype.val ((pointEquivClosedPoint X.hom).apply_symm_apply ⟨y, hyc⟩)
  have hα' : α.hom.left x = y := by
    rw [← ex, ← w445233, ← hα, Over.comp_left]
    exact (Scheme.Hom.comp_apply x'.left α.hom.left _).symm
  have : IsIso α.hom.left := inferInstanceAs (IsIso ((Over.forget _).map α.hom))
  rw! [← hα', ← α.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq, Over.w α.hom] at hy
  exact hx hy

theorem w949929 {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S) [LocallyOfFinitePresentation f]
    [Surjective g] (h : (f.smoothLocus : Set X).Nonempty) :
    ((pullback.snd f g).smoothLocus : Set ↥(pullback f g)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨z, rfl⟩ := (pullback.fst f g).surjective x
  have : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Opens.ι_preimage_self]
  have : Smooth ((pullback.fst f g ⁻¹ᵁ f.smoothLocus).ι ≫ pullback.snd f g) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_morphismRestrict (pullback.fst f g) f.smoothLocus).paste_vert (IsPullback.of_hasPullback f g))
      this
  have e := (Scheme.Hom.preimage_smoothLocus_eq (pullback.fst f g ⁻¹ᵁ f.smoothLocus).ι (pullback.snd f g)).trans
    (Scheme.Hom.smoothLocus_eq_top _)
  exact ⟨z, e.ge (Set.mem_univ (⟨z, hx⟩ : (pullback.fst f g ⁻¹ᵁ f.smoothLocus : Scheme.Opens _)))⟩

theorem w851628 {F : Type} [Field F] [PerfectField F] (X : Over (Spec (.of F))) [GrpObj X]
    [LocallyOfFiniteType X.hom] [IsReduced X.left] : Smooth X.hom := by
  let g := w756521 (algebraMap F (AlgebraicClosure F))
  have : Nonempty X.left := ⟨(MonObj.one (X := X)).left (IsLocalRing.closedPoint F)⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  let : GrpObj (Over.mk X.hom) := inferInstanceAs (GrpObj X)
  let : GrpObj (Over.mk (pullback.snd X.hom g)) := Over.grpObjMkPullbackSnd
  have : LocallyOfFiniteType (Over.mk (pullback.snd X.hom g)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom g))
  exact w504408 (Over.mk (pullback.snd X.hom g))
    (w949929 X.hom g X.hom.dense_smoothLocus_of_perfectField.nonempty)

theorem w907513 {X S : Scheme} (f : X ⟶ S) {F : Type} [Field F] (g : Spec (.of F) ⟶ S)
    (h : Smooth (pullback.snd f g)) : Smooth (f.fiberToSpecResidueField (g (IsLocalRing.closedPoint F))) := by
  obtain ⟨⟨y, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField F S).symm.surjective g
  have e : (Scheme.SpecToEquivOfField F S).symm ⟨y, φ⟩ (IsLocalRing.closedPoint F) = y :=
    Scheme.fromSpecResidueField_apply y _
  rw [e]
  have : Surjective (Spec.map φ) := ⟨fun _ => ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (g := Spec.map φ) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  change Smooth (pullback.snd (pullback.snd f (S.fromSpecResidueField y)) (Spec.map φ))
  rw [← pullbackLeftPullbackSndIso_hom_snd]
  have : Smooth (pullback.snd f (Spec.map φ ≫ S.fromSpecResidueField y)) := h
  infer_instance

theorem w475692.v275329 [IsDiscreteValuationRing O] [PerfectField (IsLocalRing.ResidueField O)] [GrpObj G]
    (h : w475692 c G j) (w156835 : IsReduced (pullback G.hom (w756521 (IsLocalRing.residue O)))) :
    Smooth G.hom := by
  have := h.proper
  have := h.flat
  refine Smooth.of_smooth_fiberToSpecResidueField G.hom fun y => ?_
  by_cases hy : y.asIdeal = ⊥
  · have e : y = w756521 O.subtype (IsLocalRing.closedPoint K) := by
      refine PrimeSpectrum.ext (hy.trans ?_)
      change ⊥ = (IsLocalRing.maximalIdeal K).comap O.subtype
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ O.subtype_injective]
    let : GrpObj (Over.mk A.X.hom) := A.grp
    have := smooth_of_grpObj A.X.hom
    rw [e]
    refine w907513 G.hom _ ?_
    rw [← h.w630204.isoPullback_inv_snd]
    infer_instance
  · have e : y = w756521 (IsLocalRing.residue O) (IsLocalRing.closedPoint (IsLocalRing.ResidueField O)) := by
      refine PrimeSpectrum.ext ((IsLocalRing.eq_maximalIdeal (y.2.isMaximal hy)).trans ?_)
      change _ = (IsLocalRing.maximalIdeal _).comap (IsLocalRing.residue O)
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    let : GrpObj (Over.mk G.hom) := inferInstanceAs (GrpObj G)
    let : GrpObj (Over.mk (pullback.snd G.hom (w756521 (IsLocalRing.residue O)))) := Over.grpObjMkPullbackSnd
    have : LocallyOfFiniteType (Over.mk (pullback.snd G.hom (w756521 (IsLocalRing.residue O)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
    have : IsReduced (Over.mk (pullback.snd G.hom (w756521 (IsLocalRing.residue O)))).left := w156835
    rw [e]
    exact w907513 G.hom _
      (w851628 (Over.mk (pullback.snd G.hom (w756521 (IsLocalRing.residue O)))))

end w595962
