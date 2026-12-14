import P.M78178

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

def w221801 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → w371196 ξ κ → w369569 ξ κ

def w846465 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → w429475 ξ κ → w371196 ξ κ

def w471886 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a b : σ × Fin n → ℝ≥0), w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    w253808 ξ κ Z w top bot N s a b (w904492.w628217.w220534 (w904492.w143928.v254319 (w080701.w702044 p) p) (ξ Z w b))

end w439130.w906888.w565755.w569116
