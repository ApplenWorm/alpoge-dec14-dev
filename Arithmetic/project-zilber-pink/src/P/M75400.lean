module
public import P.M46673

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

def w235713 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * w304546 M τ z c) →
            IsUnit (w105714 γ τ).det ∧ A = (w105714 γ τ)⁻¹ᵀ

def w305893 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w823174 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * w304546 M τ z c) →
            h 0 ^ 2 = (w105714 γ τ).det

end w439130.w611278

