import P.M23115

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def w646265 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def w843187 : Prop := w521680 → w565755.w279704 →
  w134372 fun {p} _ _ {_} {n} ζ ξ κ => w987148 ξ → w970193 ζ ξ κ → w168363 ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (w080701.w702044 p)), α ≠ γ → w369767 (fun ω α => Z α ω) →
      ∃ c, w718939 ξ κ Z (1 : Matrix A A (v608917 p)) α γ (w646265 α γ j) F c

def w933198 : Prop := w521680 →
  w134372 fun {p} _ _ {_} {n} ζ ξ κ => w987148 ξ → w970193 ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (w080701.w702044 p)), α ≠ γ → w369767 (fun ω α => Z α ω) →
      ∃ c, w718939 ξ κ Z (1 : Matrix A A (v608917 p)) α γ (w646265 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
      (w : Matrix σ A (v608917 p)) (α γ : σ) (j : Fin n) (F : Finset (w080701.w702044 p)), α ≠ γ →
      w369767 (fun ω α => Z α ω) → w012146 w → ∃ c, w718939 ξ κ Z w α γ (w646265 α γ j) F c

end w439130.w906888.w565755.w569116
