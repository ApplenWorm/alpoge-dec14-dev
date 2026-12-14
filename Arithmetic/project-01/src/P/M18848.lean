import P.M58520
import P.M54520

namespace w595962

open Matrix w807688 NumberField IntermediateField

def w937766 (R : (w340002 × w340002) × ℕ → List w965667) (b : ℕ) : Prop := w929178 R b ∧
  ∀ (α δ : w340002) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : w589644 ℚ⟮α⟯, w807485 x A → w807485 y B → ¬ w926949 A B

def w849003 : Prop := ∀ [Primcodable w340002], w196296 →
  (w313156.v878938 → ∀ b, ∃ R, Computable R ∧ w937766 R b) ∧
    (w313156.w547078 → ∃ R, Computable R ∧ ∀ b, w937766 R b)

variable (β : ℕ → ℕ)

def w285235 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, w418149 (β n) n fun {K A e g} F =>
  ∀ (B : w589644 K) (F' : w683817 B e g) χ E E', w063272 χ → w223412 F.complex E k.factorial →
    w223412 F'.complex E' k.factorial → (∀ s, w403993 (F.law s) (χ s) E E) →
    (∀ s, w403993 (F'.law s) (χ s) E' E') → w926949 A B → ∃ a : Matrix (v589840 g) (v589840 g) ℤ, IsUnit a ∧
      v551114 F.complex F'.complex a ∧ (∀ s, w290905 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def w385200 [Primcodable w340002] : Prop := ∃ T : (w340002 × ℕ) × w965667 × w965667 → Bool, Computable T ∧
  ∀ (α : w340002) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : w589644 ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → w205631 (β n) n A → w205631 (β n) n B → w807485 x A → w807485 y B →
      (T ((α, n), x, y) = true ↔ w926949 A B)

end w595962
