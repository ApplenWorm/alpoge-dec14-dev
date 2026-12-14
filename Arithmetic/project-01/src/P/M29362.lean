import Mathlib

namespace w295547

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def v080867 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def w098372 (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, v080867 P x ≤ c * v080867 Q x

structure v732368 (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ v080867 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, v080867 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * v080867 P x

def w739545 (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, v080867 P ((↑) ∘ x i) ≤ ρ

def w331429 (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def w245430 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end w295547
