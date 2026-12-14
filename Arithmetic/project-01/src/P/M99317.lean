module
public import P.M16806

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w503927 (τ : Matrix (Fin g) (Fin g) ℂ) : w574215 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem w475054 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    w708874 (w503927 τ) = τ := by
  ext i j
  rw [w412351]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [w503927, h.le, not_le.2 h, h.ne]
  · simp only [w503927, le_refl, dite_true, ite_true]
    ring
  · simp [w503927, h.le, not_le.2 h, h.ne, hτ.apply i j]

def w717405 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : w594081 g → ℂ) : w594081 g → ℂ :=
  fun o => o.elim (x none * factor (w144437 x)) fun p => w503927 (act (w144437 x)) p

theorem w705547 {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : w594081 g → ℂ) :
    w144437 (w717405 act factor x) = act (w144437 x) := by
  exact w475054 (hact _ (w047290 _))

theorem w520976 (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : w594081 g → ℂ) :
    w717405 act factor x none = x none * factor (w144437 x) := rfl

def w452761 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def w990612 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def w313589 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end w439130.w611278
