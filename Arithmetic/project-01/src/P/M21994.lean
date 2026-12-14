import Mathlib

namespace w588922

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

structure w479928 (τ : R →+ ℤ) : Prop where
  comm : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x ≠ 0, 0 < τ (star x * x)
  mul_le : ∀ x y, τ (star (x * y) * (x * y)) ≤ τ (star x * x) * τ (star y * y)

def w818809 (h : Matrix ι ι R) : Prop := IsUnit h ∧ hᴴ = h ∧ ∃ (d : ℕ) (γ : Matrix ι ι R), d ≠ 0 ∧ d • h = γᴴ * γ

variable (R ι) in
def w574526 (N : ℕ) : Prop := ∀ h : Fin (N + 1) → Matrix ι ι R, (∀ k, w818809 (h k)) →
  ∃ a b, a ≠ b ∧ ∃ U : Matrix ι ι R, Uᴴ * h a * U = h b

def w374764 (β : Matrix ι ι R) (d d' : ℕ) (u : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  uᴴ * u = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) ∧ ∃ (k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (w : Matrix ι (ι ⊕ ι) R),
    k' * k = 1 ∧ (k.map (Int.cast : ℤ → R) * u).toRows₂ = β * (k.map (Int.cast : ℤ → R) * u).toRows₁ + d • w

def w404639 (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end w588922
