module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w291805
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def w754288 (p : ℝ) : ℝ := p - p * Real.log p

def v127925 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.w987722 (fun ω => R < |(X ω : ℝ)|) + μ₂.w987722 (fun ω => R < |(Y ω : ℝ)|)

def w852923 (μ : w403676 Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.w987722 (fun ω => lam ω = l) *
    w754288 (μ.w987722 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.w987722 (fun ω => lam ω = l))

def w164142 (ε : ℝ) (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.w249543 ∧ μ₂.w249543 ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.w987722 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.w987722 fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.w987722 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.w987722 fun ω => mu ω = l) ∧
  (μ₁.v227210 μ₂).w321621 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end w387988.w898504.w291805
