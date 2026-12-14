module
public import P.M38405
public import P.M99488

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w293855

theorem v548843 {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
    (a : L →+* w687479) (ψ : K →+* F) (hK : ∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K))
    (hψ : ψ.comp (algebraMap L K) = (algebraMap w687479 F).comp a) {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent L x) : LinearIndependent w687479 (ψ ∘ x) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  letI : Algebra L w687479 := a.toAlgebra
  haveI : IsScalarTower ℚ L w687479 := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ w687479) ((algebraMap L w687479).comp (algebraMap ℚ L))) r
  let L₁ : IntermediateField L w687479 := IntermediateField.adjoin L (Set.range g)
  haveI : FiniteDimensional L L₁ := IntermediateField.finiteDimensional_adjoin fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).tower_top
  let j₁ : L₁ →+* F := (algebraMap w687479 F).comp L₁.val.toRingHom
  let S₃ : Subfield F := Subfield.closure (Set.range j₁ ∪ Set.range ψ)
  let p : L₁ →+* S₃ := j₁.codRestrict S₃ fun l => Subfield.subset_closure (Or.inl ⟨l, rfl⟩)
  let q : K →+* S₃ := ψ.codRestrict S₃ fun k => Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  have hpq : p.comp (algebraMap L L₁) = q.comp (algebraMap L K) := by
    ext l
    show algebraMap w687479 F (L₁.val (algebraMap L L₁ l)) = ψ (algebraMap L K l)
    rw [AlgHom.commutes]
    exact (RingHom.congr_fun hψ l).symm
  have w005232 : Subfield.closure (Set.range p ∪ Set.range q) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    let T : Subfield F := (Subfield.closure (Set.range p ∪ Set.range q)).map S₃.subtype
    have hT : S₃ ≤ T := by
      show Subfield.closure _ ≤ T
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨p l, Subfield.subset_closure (Or.inl ⟨l, rfl⟩), rfl⟩
      · exact ⟨q k, Subfield.subset_closure (Or.inr ⟨k, rfl⟩), rfl⟩
    obtain ⟨w, hw, hwz⟩ := hT z.2
    rwa [show w = z from Subtype.ext hwz] at hw
  have hcomp := w439130.w611278.w681870.w217716.w796349.w369136 (L := L) (K := K) p q
    (fun y hy => hK y hy.isIntegral) hpq w005232
  have e1 : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
  letI : Algebra L₁ S₃ := p.toAlgebra
  obtain ⟨-, h2, -⟩ := hcomp
  rw [e1] at h2
  have w251804 := h2 n x hx
  let l : Fin n → L₁ := fun i => ⟨g i, IntermediateField.subset_adjoin L _ ⟨i, rfl⟩⟩
  have hcoe : ((∑ i ∈ s, l i • q (x i) : S₃) : F) = ∑ i ∈ s, g i • (ψ ∘ x) i := by
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hsum : ∑ i ∈ s, l i • q (x i) = 0 := Subtype.ext (hcoe.trans hg)
  exact congrArg Subtype.val (linearIndependent_iff'.1 w251804 s l hsum i hi)

end w439130.w611278.Dual.w293855

namespace w439130.w611278.Dual

public theorem w263441 : w035847 := by
  intro L K F _ _ _ _ _ _ a ψ hK hψ htop
  refine ⟨hψ, ?_, ?_⟩
  · have e1 : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have e2 : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› := Algebra.algebra_ext _ _ fun _ => rfl
    rw [e1, e2]
    intro n x hx
    exact w293855.v548843 a ψ hK hψ x hx
  · have h := congrArg IntermediateField.toSubfield htop
    rwa [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at h

end w439130.w611278.Dual
