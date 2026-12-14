import P.M16327

namespace w595962

open w807688 NumberField IntermediateField

def w085875 (b : ℕ) (δ : w340002) {K : w870640} (A : w589644 K) : Prop :=
  dim A ≤ b ∧ ∀ (w : w793557 K) (E : v200799 w), ‖E.e δ‖ = 1 → w966096 A w

def w686115 (R : (w340002 × w340002) × ℕ → List w965667) (b : ℕ) : Prop :=
  ∀ (α δ : w340002) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : w589644 ℚ⟮α⟯, w085875 b (2 * δ) A ∧ w807485 x A) ∧
      ∀ A : w589644 ℚ⟮α⟯, w085875 b (2 * δ) A → ∃ x ∈ R ((α, δ), b), w807485 x A

def w631739 : Prop := ∀ [Primcodable w340002], w196296 →
  (w313156.v878938 → ∀ b, ∃ R, Computable R ∧ w686115 R b) ∧
    (w313156.w547078 → ∃ R, Computable R ∧ ∀ b, w686115 R b)

end w595962
