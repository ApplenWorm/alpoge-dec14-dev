module
public import P.M53833

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.v722125
open Dual IntermediateField Filter
open scoped NNReal

def w550675 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra w687479 F] [Algebra w687479 Ω] (s : w267866)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[w687479] Ω) (g : ℕ) (t : Fin g → F), v359387 w687479 t →
  w549286 s.v η t → w578634 w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬w204336 a w₀ ![a' f]

def w136044 : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra w687479 Φ] [Algebra w687479 Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[w687479] Ψ) (S : Set Φ), (∀ n, w578634 W (l n) = w) →
  (∀ n, w578634 W (l' n) = w) → adjoin w687479 S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end w439130.w611278.w561494.v722125
