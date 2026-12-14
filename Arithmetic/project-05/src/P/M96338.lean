module
public import P.M51548

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open w439130.V w439130.V.w214750

theorem w144051 : w836347 := by
  intro X g hX
  let F : IntermediateField ℚ X.K :=
    (Subfield.closure (X.z.A : Set X.K)).toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    rcases i with k | l
    · exact X.mem.1 k
    · exact X.mem.2.1 l
  have htop : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) = ⊤ := w439130.V.w618655.Field.v686540.top hX
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ X.K))

end w439130.v262029.w374723.w838338
