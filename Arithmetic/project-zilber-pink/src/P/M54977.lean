import P.M28939
import P.M85226
set_option autoImplicit false
noncomputable section
namespace w056784.L
open w810138 w228282
open w299695 (E)
open w228282.w642562 (w870640 ht w703009 w902915)
def w727173 : Prop := ∀ g M, v080436 7 g M → ∀ r R, w863139 g r M R → ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ N : ℕ, w117227 (w902915 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end w056784.L
