module
public import P.M36371

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w201275 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    w365219 (w004090 γ τ) 0 0 ((w105714 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (w105714 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * w365219 τ 0 0 z

def w038381 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → w823174 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ s : ℂ, w201275 γ τ s →
        s ^ 2 = (w105714 γ τ).det

def w728083 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → w823174 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ s : ℂ, w201275 γ τ s →
        s ^ 2 = c * (w105714 γ τ).det

def w922117 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → w823174 K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ, w201275 γ τ s ∧
        s ^ 2 = (w105714 γ τ).det

def w921234 : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ s₁ s₂ : ℂ,
        w201275 γ₁ (w004090 γ₂ τ) s₁ → w201275 γ₂ τ s₂ →
          w201275 (γ₁ * γ₂) τ (s₁ * s₂)

def w839591 : Prop :=
  w728083 → w922117 → w038381

end w439130.w611278

