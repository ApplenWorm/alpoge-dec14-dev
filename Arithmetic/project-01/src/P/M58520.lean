import P.M72561

namespace w595962

open w807688 NumberField IntermediateField

def w929178 (R : (w340002 × w340002) × ℕ → List w965667) (b : ℕ) : Prop :=
  ∀ (α δ : w340002) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : w589644 ℚ⟮α⟯, w085875 b δ A ∧ w807485 x A) ∧
      ∀ A : w589644 ℚ⟮α⟯, w085875 b δ A → ∃ x ∈ R ((α, δ), b), w807485 x A

def w380746 : Prop := (∃ _ : Primcodable w340002, w196296) ∧ ∀ [Primcodable w340002], w196296 →
  (w313156.v878938 → ∀ b, ∃ R, Computable R ∧ w929178 R b) ∧
    (w313156.w547078 → ∃ R, Computable R ∧ ∀ b, w929178 R b)

end w595962
