import P.M34646

namespace w523715

open CategoryTheory NumberField IntermediateField Module

def w604030 (L : (v864631 × v864631) × ℕ → List (List v864631 × List (List (v864631 × List ℕ))))
    (b : ℕ) : Prop := w548041 L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : w864268 ℚ⟮α⟯, w807485 x A → w807485 y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def w849003 : Prop := ∀ [Primcodable v864631], w196296 →
  (w313156.v878938 → ∀ b, ∃ L, Computable L ∧ w604030 L b) ∧
    (w313156.w547078 → ∃ L, Computable L ∧ ∀ b, w604030 L b)

end w523715
