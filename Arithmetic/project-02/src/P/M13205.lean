import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w225314

theorem w170162 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (a b : Ω) :
    adjoin k {(⟨a, subset_adjoin k _ (by simp)⟩ : adjoin k ({a, b} : Set Ω)),
      ⟨b, subset_adjoin k _ (by simp)⟩} = ⊤ := by
  apply map_injective (adjoin k ({a, b} : Set Ω)).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, Set.image_pair]
  rfl

end w225314

theorem w225314 : w450903 := by
  intro k _ G
  let x0 : AlgebraicClosure (RatFunc k) := algebraMap (RatFunc k) _ RatFunc.X
  obtain ⟨w253539, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (aeval x0 G) two_pos
  let E := adjoin k ({x0, w253539} : Set (AlgebraicClosure (RatFunc k)))
  refine ⟨E, inferInstance, inferInstance, ⟨x0, subset_adjoin k _ (by simp)⟩,
    ⟨w253539, subset_adjoin k _ (by simp)⟩, ?_, ?_, w225314.w170162 x0 w253539⟩
  · have h1 : Transcendental k x0 :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc k) _).injective).2
        RatFunc.transcendental_X
    exact fun h ↦ h1 ((isAlgebraic_algHom_iff E.val E.val.injective).2 h)
  · apply Subtype.val_injective
    rw [IntermediateField.coe_pow]
    change w253539 ^ 2 = E.val (aeval _ G)
    rw [← aeval_algHom_apply]
    exact hy0

end w439130.w705092.w113691
