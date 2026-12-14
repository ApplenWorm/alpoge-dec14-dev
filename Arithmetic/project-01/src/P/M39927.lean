import P.M80168

namespace w523715

open NumberField IntermediateField Module

def w864268.w085875 {K : w186652} (A : w864268 K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.v931964 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.w966096 w

def w380344 (L : (v864631 × v864631) × ℕ → List (List v864631 × List (List (v864631 × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : w864268 ℚ⟮α⟯, A.w085875 b (2 * δ) ∧ w807485 x A) ∧
      ∀ A : w864268 ℚ⟮α⟯, A.w085875 b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), w807485 x A

def w631739 : Prop := ∀ [Primcodable v864631], w196296 →
  (w313156.v878938 → ∀ b, ∃ L, Computable L ∧ w380344 L b) ∧
    (w313156.w547078 → ∃ L, Computable L ∧ ∀ b, w380344 L b)

end w523715
