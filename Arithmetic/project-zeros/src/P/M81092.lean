module

public import P.M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w883580.Field.v690086.w178017 L)

def w089674 {σ : Type} [Fintype σ] [DecidableEq σ] {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w464112 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, w131897 → w778835 w.D (q α), w369767 (fun o α => X α o) →
    w.v090508 (w.w551967 J X) R D (ε * Real.sqrt (Fintype.card σ))

end w920300
