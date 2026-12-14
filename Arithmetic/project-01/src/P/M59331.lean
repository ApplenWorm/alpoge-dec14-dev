module
public import P.M84769

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix MvPolynomial

def w280053 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ), P.IsPrime →
    (∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 →
      ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → ι → ℂ) (w₀ : Fin d → ℂ),
        IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
        Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ P ∧
        ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ P ∩ O ⊆ Φ '' V) →
    Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk P h))

def w702073 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    haveI : NeZero M := ⟨hM.ne'⟩
    ∀ s, w867966 s → ∀ x ∈ zeroLocus ℂ (w341971 g M),
      eval x (w940067 M s) ≠ 0 →
        ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → w935068 g M → ℂ)
          (w₀ : Fin d → ℂ), IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
          Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ (w341971 g M) ∧
          ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ (w341971 g M) ∩ O ⊆ Φ '' V

def w500792 : Prop :=
  ∀ (g M : ℕ) [NeZero M], 4 ∣ M → ∀ v : (Fin g → Fin 2) × (Fin g → Fin 2),
    ∃ u : (Fin g → Fin 4) × (Fin g → Fin 4), (∀ j, (u.1 j : ℕ) % 2 = v.1 j ∧
      (u.2 j : ℕ) % 2 = v.2 j) ∧ X (w936420 M u) ∉ w341971 g M

end w439130.w611278
