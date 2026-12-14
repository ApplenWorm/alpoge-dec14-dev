module
public import P.M38560
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

def w184533 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  w011706 M (w730529 τ w.1) w.2.1 w.2.2.1 w.2.2.2

def w411949 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : w969611 ι d), 𝒢.v381033 P h ∧ eval (𝒢.v812463 p) 𝒢.w739387 ≠ 0

def w287702 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : w574215 g → ℂ, ‖t‖ < ε → w137641 (w730529 τ t)) ∧
      ContDiffOn ℂ 1 (w184533 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (w184533 M τ) (0, z₀, 1, 1))

def w659538 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
      (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (w200916 M τ z₀),
          zeroLocus ℂ (w211493 g M) ∩ O ⊆ w184533 M τ '' U

def w112124 : Prop :=
  w277443 → w006818 → w639254 → w287702

def w549922 : Prop :=
  w446931 → w454185 → w287702 → w659538 →
    w411949 → w197130

end w439130.w611278
