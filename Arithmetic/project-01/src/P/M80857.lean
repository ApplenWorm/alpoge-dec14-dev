import P.M21610

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w878357 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ w499241 g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖w814753 M τ‖ ^ 4 ^ g ≤ ‖w344779 M T τ‖ → ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ) ∧
    w893002 (v089970 γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |w040329 (v089970 γ.1 τ) i j| ≤ C * (1 + Y)
def w031758 : Prop := ∀ g (τ : ℂ → w300491 g), w750543 (w536605 τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ w499241 g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • w814766 (τ 0) - w814766 (τ t)).PosSemidef ∧ ((3 : ℝ) • w814766 (τ t) - w814766 (τ 0)).PosSemidef
def w660895 : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, w496948 𝔥 τ → w496948 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  v699124 (𝔥 : Set (v460876 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, v699124 (𝔫 : Set (v460876 g ℚ)) N'

end w810138
