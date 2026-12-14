import P.M58304
import P.M46262
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w645496 (w870640 w231743 v489348)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w781503 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ c : ℕ, c ≤ w299695.E 0 R₀ ∧
  ∀ Y w219439 : ℕ, 2 ≤ Y → 0 < w219439 → w219439 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ w219439
def w840830 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ c : ℕ, c ≤ w299695.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end w810138.w527224
