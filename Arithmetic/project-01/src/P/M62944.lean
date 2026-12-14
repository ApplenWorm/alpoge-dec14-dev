module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

def w891226 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), w137641 τ →
    w807951 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • w778996 τ p q

def w680413 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → w137641 τ →
    w807951 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • w778996 τ p q

def w014552 : Prop :=
  w891226 → w252866 → w680413

end w439130.w611278
