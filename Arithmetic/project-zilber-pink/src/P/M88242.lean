module

public import P.M89264

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

def w926974 (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → w935068 g M) (b : w935068 g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ ×
        MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ w101956 M ∧
        ℓ i (0, monomial m 1) ∈ w101956 M) ∧
      ∀ A B, w169616 M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def w228532 : Prop :=
  ∀ g M : ℕ, w302764 g M → w807343 g M → w574196 g →
    w926974 g M

end w439130.w611278
