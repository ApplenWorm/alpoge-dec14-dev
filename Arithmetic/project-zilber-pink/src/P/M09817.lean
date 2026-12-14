import P.M78966

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

def w700674 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    w253808 ξ κ Z w top bot N s a b₁ c₁ → w253808 ξ κ Z w top bot N s a b₂ c₂ →
    w253808 ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def w179808 : Prop := w221801 → w846465 → w700674 → w471886 → w361283 →
  w477142 → w565755.w279704 → w849815

end w439130.w906888.w565755.w569116
