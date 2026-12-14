module
public import P.M39924

@[expose] public section

namespace w387988.v622112


theorem w603728 {M : Type} [Field M] [NumberField M] (κ : M →+* ℂ)
    (S : Set ℂ) (hS : S.Finite) (w873088 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ),
      κ'.comp (algebraMap M M') = κ ∧ S ⊆ Set.range κ' := by
  set E : IntermediateField ℚ ℂ := κ.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ κ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField κ.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (w873088 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have w529410 : ∀ x : M, κ x ∈ E := fun x => le_sup_left (a := κ.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra M E := (κ.codRestrict E w529410).toAlgebra
  refine ⟨E, inferInstance, inferInstance, inferInstance, E.val.toRingHom, ?_, ?_⟩
  · ext x
    rfl
  · intro s hs
    exact ⟨⟨s, le_sup_right (a := κ.toRatAlgHom.fieldRange) (IntermediateField.subset_adjoin ℚ S hs)⟩, rfl⟩

end w387988.v622112
