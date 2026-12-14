module
public import P.M64671

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w019716
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w488619 (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) ≤ NumberField.house x := by
  unfold NumberField.house
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at]
  exact NumberField.norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)

theorem w794659 (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) = NumberField.house x := by
  refine le_antisymm (w488619 τ x) ?_
  simpa using w488619 τ.symm (τ x)

theorem w871783 (τ : L ≃ₐ[ℚ] L) (u : 𝓞 L) :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  have h : (((τ • u : 𝓞 L)) : L) = τ (u : L) := rfl
  rw [h, w794659]

end w883580.Field.v690086.w019716
