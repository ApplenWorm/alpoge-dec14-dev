module
public import P.M40513

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w770130 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

def w247581 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i, w909634 (S i) τ (a i) (z i)

def w682693 (a : Fin 4 → Fin g → ℝ) (α : Fin g → Fin 2) : Fin 4 → Fin g → ℝ :=
  fun i j => ∑ k, w770130 i k * a k j + ((α j : ℕ) : ℝ) / 2

def w030128 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) : Fin 4 → Fin g → ℂ :=
  fun i j => ∑ k, (w770130 i k : ℂ) * z k j + ((β j : ℕ) : ℂ) / 2

def w122150 (a : Fin 4 → Fin g → ℝ) (β : Fin g → Fin 2) : ℂ :=
  ((2 : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * a 0 j))

end w439130.w611278
