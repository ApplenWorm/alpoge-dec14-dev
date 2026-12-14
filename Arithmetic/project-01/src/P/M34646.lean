import P.M39927

namespace w523715

open NumberField IntermediateField Module

def w548041 (L : (v864631 × v864631) × ℕ → List (List v864631 × List (List (v864631 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : w864268 ℚ⟮α⟯, A.w085875 b δ ∧ w807485 x A) ∧
      ∀ A : w864268 ℚ⟮α⟯, A.w085875 b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), w807485 x A

def w380746 : Prop := (∃ _ : Primcodable v864631, w196296) ∧ ∀ [Primcodable v864631],
  w196296 → (w313156.v878938 → ∀ b, ∃ L, Computable L ∧ w548041 L b) ∧
    (w313156.w547078 → ∃ L, Computable L ∧ ∀ b, w548041 L b)

end w523715
