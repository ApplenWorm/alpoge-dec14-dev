import P.M58304
import P.M80857
set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w383857 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, w496948 𝔥 τ → w496948 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  v699124 (𝔥 : Set (v460876 g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, v699124 (𝔫 : Set (v460876 g ℚ)) N'

end w810138
