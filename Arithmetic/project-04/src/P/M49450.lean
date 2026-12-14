module
public import P.M39924

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem w502047 (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F]
    [FiniteDimensional K F] :
    ∃ (ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      (∀ σ x, ι (ρ σ x) = σ (ι x)) ∧ ρ.range.index ≠ 0 ∧ ρ.range.index ≤ finrank K F := by
  classical
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  have : Algebra.IsAlgebraic K (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.trans K F (AlgebraicClosure F)
  have : IsAlgClosure K (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
  let ι : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure F := IsAlgClosure.equiv K _ _
  let r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F) :=
    { toFun := fun σ => σ.restrictScalars K
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  let e := AlgEquiv.autCongr ι.symm
  refine ⟨ι, (e : (AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F) →*
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)).comp r, ?_, ?_⟩
  · intro σ x
    simp [e, r, AlgEquiv.autCongr]
  · rw [MonoidHom.range_comp, Subgroup.index_map_equiv]
    let g : (AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F) → (F →ₐ[K] AlgebraicClosure F) :=
      fun a => (a : AlgebraicClosure F →ₐ[K] AlgebraicClosure F).comp
        (IsScalarTower.toAlgHom K F (AlgebraicClosure F))
    have key : ∀ a b, g a = g b ↔ a⁻¹ * b ∈ r.range := by
      intro a b
      constructor
      · intro h
        have hfix : ∀ x : F, (a⁻¹ * b) (algebraMap F (AlgebraicClosure F) x) =
            algebraMap F (AlgebraicClosure F) x := by
          intro x
          have hx := DFunLike.congr_fun h x
          simp only [g, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom] at hx
          rw [AlgEquiv.mul_apply, ← hx]
          exact a.symm_apply_apply _
        refine ⟨{ (a⁻¹ * b).toRingEquiv with commutes' := hfix }, ?_⟩
        exact AlgEquiv.ext fun _ => rfl
      · rintro ⟨σ, hσ⟩
        have hb : b = a * r σ := by rw [hσ, mul_inv_cancel_left]
        subst hb
        refine AlgHom.ext fun x => ?_
        simp [g, r]
    let q : (AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F) ⧸ r.range →
        (F →ₐ[K] AlgebraicClosure F) :=
      fun c => Quotient.liftOn' c g fun a b h => (key a b).2 (QuotientGroup.leftRel_apply.mp h)
    have hq : Function.Injective q := by
      intro c₁ c₂ h
      induction c₁ using QuotientGroup.induction_on
      induction c₂ using QuotientGroup.induction_on
      exact QuotientGroup.eq.mpr ((key _ _).1 h)
    have : Finite ((AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F) ⧸ r.range) := Finite.of_injective q hq
    refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
    rw [Subgroup.index_eq_card]
    exact (Nat.card_le_card_of_injective q hq).trans (Field.finSepDegree_le_finrank K F)

end w387988.v622112
