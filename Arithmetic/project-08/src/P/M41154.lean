module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w011431 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] (σ₁ σ₂ : L →+* ℂ),
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (σ₁ x) = σ₂ x

def w991238 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ → ∀ x : Fin 3 → ZMod p,
      ∃ f : ModularForm (Gamma p) k, (∀ τ, f τ = w349535 κ s τ x) ∧
        (∀ m, ∃ a : ℤ, (qExpansion p f).coeff m = a) ∧
        (∀ m < (n + s * p) / 24, (qExpansion p f).coeff m = 0) ∧
        (qExpansion p f).coeff ((n + s * p) / 24) =
          ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def w198380 : Prop := w308295 → w991238

end w439130.v262029.v131027
