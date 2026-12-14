import P.M41348
import P.M29592

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w158015 : w946329 := by
  intro L Ω K _ _ _ _ _ t x ht hx D hD
  have := hx.closed
  obtain ⟨s, hs, h⟩ := w657597.w508209.1 hD
  obtain ⟨u, n, m, hn, hm, -⟩ := w657597.w211147 D (⊤ : ValuationSubring K)
  refine ⟨n, m, s ^ n, hn, hm, pow_ne_zero n hs, fun V hV a ha => ?_⟩
  have h0 : ∏ T, a T ^ m T ≠ 0 := Finset.prod_ne_zero_iff.2 fun T _ => zpow_ne_zero _ (ha T).2.1
  have e : V.valuation (∏ T, a T ^ m T) = w657597.v115716 D V ^ n := by
    rw [← w657597.w369150, ← w657597.w023851]
    refine ⟨1, m, one_pos, fun S => by simp [hm], ?_⟩
    rw [pow_one, Finsupp.prod_of_support_subset m (s := D.support) (fun S hS => ?_) _ (fun _ _ => zpow_zero _),
      ← Finset.prod_coe_sort D.support, map_prod]
    · refine Finset.prod_congr rfl fun T _ => ?_
      rw [map_zpow₀]
      congr 1
      refine le_antisymm (Finset.le_sup (ha T).1) (Finset.sup_le fun e he => ?_)
      have := (V.valuation_le_one_iff _).2 ((ha T).2.2 e he)
      rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (ha T).2.1))] at this
    · refine Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hS ?_
      simpa [h0] using hm S
  rw [← V.valuation_le_one_iff, map_div₀, e, map_pow]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ zero_le' (h V hV) n) zero_le'

end w439130.w893729.Inter
