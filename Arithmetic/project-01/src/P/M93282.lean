module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def w137641 (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev w935068 (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def w304546 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : w935068 g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def w667951 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) : ℂ :=
  w304546 M τ 0 c

abbrev w574215 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def w629181 (p : w574215 g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def w424508 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M)
    (p : w574215 g) : ℂ :=
  deriv (fun t : ℂ => w667951 M (τ + t • w629181 p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (w574215 g) → w935068 g M

def w593078 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (w574215 g) =>
    t.elim (w667951 M τ (f s)) fun p => w424508 M τ (f s) p).det

def w277345 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def w046480 {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def w274347 (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end w439130.w611278
