import P.M95438

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

def w221801 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → w371196 ξ κ → w369569 ξ κ

def w846465 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → w429475 ξ κ → w371196 ξ κ

def w096815 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    w253808 ξ κ Z w top bot N s a b₁ c₁ → w253808 ξ κ Z w top bot N s a b₂ c₂ →
    w253808 ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def w471886 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a b : σ × Fin n → ℝ≥0), w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    w253808 ξ κ Z w top bot N s a b (w904492.w628217.w220534 (w904492.w143928.v254319 (w080701.w702044 p) p) (ξ Z w b))

open Classical in
def w361283 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    w718939 ξ κ Z w (top β) (bot β) (w842399 (top β) (bot β) a)
      (insert ((s.coeff 0 : w080701.w702044 p)) (Finset.univ.image fun v => ((N v : v608917 p).coeff 0 : w080701.w702044 p))) c →
    w253808 ξ κ Z w top bot N s a (w842399 (top β) (bot β) a) c

def w477142 : Prop := w521680 → w565755.w279704 →
  w134372 fun {p} _ _ {_} {n} ζ ξ κ => w987148 ξ → w970193 ζ ξ κ → w168363 ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (w080701.w702044 p)), α ≠ γ →
      w369767 (fun ω α => Z α ω) → w012146 w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      w004246 (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, w718939 ξ κ Z w α γ e F c

def w353902 : Prop := w221801 → w846465 → w096815 → w471886 → w361283 →
  w477142 → w565755.w279704 → w849815

end w439130.w906888.w565755.w569116
