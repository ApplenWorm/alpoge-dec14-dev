import P.M58304
import P.M21610
set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w282969 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ c' η : ℝ, c'⁻¹ ≤ w299695.E 4 R₀ ∧
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ v977017 g c c' η

end w810138
