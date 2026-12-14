import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w853549 : w947228 := by
  intro G hS w833363 w144644 hR hVx
  have cl := G.w482450
  suffices h : w491454 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.v121985 (M.gen X β) = X.K x) ∧
      M.w393737 X (-1) β.1 (M.gen X β) = 1 ∧ β.2.v121985 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.v259673 → M.gen X (S.w224517 β) = -M.gen X β ∧ β.2.v494659 1 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.v259673
    · have := (h L Ω F t hB X b S M hM (S.w224517 β)).2.1
      rwa [(h4 hβ).1, w289150.w393737, neg_div, Valuation.map_neg] at this
    · rwa [S.w104225.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.tow398337
  have basic : ∀ γ : S.w931005, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).w489988 cl.w041664 cl.w348956 cl.w302471 γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.w931005, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := w833363 L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.v259673 then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.v259673 then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [w289150.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.w768506 cl.w477299
  have hu0 := β.2.w211839 cl.w477299
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.w978195 v1.le).1 v1
  obtain ⟨d1, w456038⟩ := (S.X β.1).w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 β.2 ho
  have hrf : M.w785338 X (-1) (M.gen X β) β.1 =
      (if β ∈ S.v259673 then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [w289150.w785338, e, hV.w902229 hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, w289150.w785338, zpow_one]
    split_ifs <;> simp [hV.w668737]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have w713276 : M.w785338 X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have w472461 : β.2.v121985 (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.w620740 cl.w633397 w713276 (hgen β).1, (hgen β).2, hcusp, hrf, w456038]
    split_ifs
    · rw [β.2.w620740 cl.w633397 hr0 d1, ho]
      ring
    · rw [one_div, β.2.w926864 cl.w633397 d1]
      ring
  refine ⟨fun x hx => ?_, by rw [w289150.w393737, e, map_div₀, hn, basic, div_one], w472461, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.w381394 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, w289150.gen]
    split_ifs with hβ
    · rw [x.w620740 cl.w633397 hx0 (hD β), (w144644 L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.w926864 cl.w633397 (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [w289150.gen, w289150.gen, if_pos hβ, if_pos (S.w093545.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.w353015 L _ (S.X β.1) β.2 _ hr0
    rw [cl.w359461 L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.w620740 cl.w633397 d1 hr0, ho, w456038]; omega)), ho] at h1
    have h2 : (M.w785338 X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.v901826 / (S.X β.1).D β.2.v901826 := by
      rw [hrf, w753444.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.w424189 cl (β.2.w981085 cl (div_ne_zero w713276 (hgen β).1) w472461)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.w842322 cl h3

end w439130.w902588.v349236
