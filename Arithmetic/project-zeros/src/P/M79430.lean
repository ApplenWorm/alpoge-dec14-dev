module

public import P.M44948
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M51185
public import P.M68977
public import P.M27058
public import P.M13756
public import P.M96269

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}

def w534652 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a b,
    w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def w736196 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
    (t : ℝ≥0) a, w369767 (fun ω α => Z α ω) → w012146 w → ξ Z w (t • a) = t • ξ Z w a

def w046421 (ξ : w672285 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a b, w369767 (fun ω α => Z α ω) → w012146 w →
    w530770 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n κ x y * b y

def w516118 (ξ : w672285 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) (i : τ ↪ σ) a, w369767 (fun ω α => Z α ω) → w012146 w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def w547288 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a,
    w369767 (fun ω α => Z α ω) → w012146 w → v645707 (ξ Z w a)

def w915736 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) a
    (u : σ → v608917 p), w369767 (fun ω α => Z α ω) → w012146 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def w643152 (ξ : w672285 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → w131897 → ZMod (p ^ n))
    (w : Matrix σ A (v608917 p)) a (α γ : σ) (i : ℕ) (χ : v608917 p), α ≠ γ → w369767 (fun ω α => Z α ω) → w012146 w →
    (∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : v608917 p) ^ i * χ) • w γ)) a = ξ Z w a

def w958844 (ξ : w672285 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → w131897 → ZMod (p ^ n)) (v : Matrix Unit A (v608917 p)) (j : Fin n),
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → w012146 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω)

def w846462 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : w080701.w702044 p) :
    Matrix Unit (A ⊕ B) (v608917 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : v608917 p) ^ c * WittVector.teichmuller p t else 0

def w492574 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (v608917 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → w131897 → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (v608917 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), w369767 (fun ω α => Z α ω) → (∀ i, w012146 (L i)) →
    ∃ E : B → w131897 → ZMod (p ^ n), w369767 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tov747052.Hom W.M.tov747052) (hΦ : w322504.w289513 Φ) (hΨ : w322504.w289513 Ψ),
        (∀ y, w169362 hΦ (w169362 hΨ y) = y) ∧ ∀ i, w623087 (w169362 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end w920300.w296662.w565755.v249888
