module

public import P.M82324

@[expose] public section

namespace w387988

open Module

private theorem w528618 {F E : Type} [Field F] [Field E] [Algebra F E] {S : Set E}
    {σ : E ≃ₐ[F] E} (h : ∀ x ∈ S, σ x = x) : ∀ x ∈ IntermediateField.adjoin F S, σ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem w891563 : w956198 := by
  intro F _ _ G _ r S hS hr
  have : Finite S := hS
  have w441061 : (IntermediateField.adjoin F S).fixingSubgroup = r.ker := by
    ext σ
    rw [MonoidHom.mem_ker, hr, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x (IntermediateField.subset_adjoin F S hx), w528618⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x, ?_, ?_, w441061⟩
  · rw [← InfiniteGalois.normal_iff_isGalois, w441061]
    infer_instance
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, w441061, Subgroup.index_ker]

end w387988
