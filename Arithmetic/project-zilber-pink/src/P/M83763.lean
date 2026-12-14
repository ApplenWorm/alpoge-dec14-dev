import P.M18356
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138
open w810138.w527224 (v574918)

def w481271 : Prop := ∃ e : ℕ, ∀ g r M (c₀ : w529675 g M), 64 ∣ M → 0 < M → ∀ T ∈ w982834 g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), w228282.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.v343061 (w228282.co M) (none, c₀) T c ∈ O) →
  (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : v574918 (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (w204465 L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end w228282.w642562
