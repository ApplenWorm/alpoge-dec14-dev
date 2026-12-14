module
public import P.M75400
public import P.M04194

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

def w982179 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → w823174 K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
        w365219 (w004090 γ τ) 0 0 ((w105714 γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (w105714 γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (w105714 γ τ)⁻¹ᵀ) *ᵥ z)) *
            w365219 τ 0 0 z ^ 2

end w439130.w611278

