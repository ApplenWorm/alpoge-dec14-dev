import P.M58304
import P.M94773
set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w131997 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ w299695.E 1 R₀ ∧
  0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), w654877 c Q χ → Q.PosDef ∧ w654877 c' Q⁻¹ fun i => (χ i)⁻¹
def w824895 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ w299695.E 2 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), w654877 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def w239677 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' : ℝ, c'⁻¹ ≤ w299695.E 2 R₀ ∧
  0 < c' ∧ ∀ τ : w300491 g, v354052 c τ →
  w654877 c' (w814766 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(w040329 τ + v509967 (τ.map im)) i j| ≤ 1
def w421812 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card κ ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ w299695.E 5 R₀ ∧
 
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), w654877 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((w163463 A)ᵀ * Q * w163463 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (w163463 A)ᵀ * Q ∈ Submodule.span ℝ (w163463 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν

end w810138
