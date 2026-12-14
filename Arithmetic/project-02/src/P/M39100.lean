module
public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory

attribute [-instance] w596018.v398430

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w372481 {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem w729438 : w280301 := by
  intro w724196 F _ _ x
  obtain ⟨e, he⟩ := w724196 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(w256029, w702092 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (w702092 0) :=
    Proj.isAffineOpen_basicOpen _ _ (w274989 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ w256029 :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : w256029.residueField pt ⟶ _ :=
    w256029.descResidueField (Scheme.stalkClosedPointTo f)
  have w167635 : pt ∈ w702092 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : w256029.presheaf.germ (w702092 0) pt w167635 ≫
      w256029.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change w256029.presheaf.germ (w702092 0) pt w167635 ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((w256029.residue pt).hom
      (w256029.presheaf.germ (w702092 0) pt w167635 σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := w372481 x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    w256029.presheaf.germ (w702092 0) pt w167635 (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((w256029.residue pt).hom.comp
        ((w256029.presheaf.germ ⊤ pt trivial).hom.comp w481650.const)))
        (algebraMap ℚ _))
  · refine (he pt w167635).trans ?_
    change w793116 (0 + 1) / w793116 0 = w793116 1
    simp [w793116]
  · exact (key _).trans hgen

end w439130.V.w052580
