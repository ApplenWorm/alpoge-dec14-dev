import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w941708 : w868326 := by
  intro G w833363 w144644 hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.w931005, (∀ a ∈ M.v129527 γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ w311397 hx
    obtain ⟨-, -, w487900, -⟩ := w833363 L Ω F t hB X b S M hM γ
    obtain ⟨w633870, -, -⟩ := w144644 L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.w864849 G.w482450 w w311397, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, w487900, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (w633870 ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have w598112 : M.par (S.w224517 β) ∈ M.v129527 β := by rw [← M.w873980 β]; exact (hM.par (S.w224517 β)).1
  by_cases hy : w (M.par (S.w224517 β)) = 1
  · refine Or.inr (Or.inl (key (S.w224517 β) ?_ hy))
    rw [M.w873980 β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ w598112) hy⟩)

end w439130.w902588.v349236
