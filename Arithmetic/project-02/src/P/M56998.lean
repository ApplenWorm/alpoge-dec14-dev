import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w203388 : w525680 := by
  intro G w048310 w833363 w144644 hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have hV := hM.tow398337
  have g1 := fun i => ((w048310 L Ω F t hB X b).2 S M.tow815563 hV i).2.1
  have w487900 := (w833363 L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨w633870, w485342, w103784⟩ := w144644 L Ω F t hB X b S M hM β
  obtain ⟨m, m1, w066881⟩ := w103784 a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (w633870 ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at w066881 p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at w487900
  have w085608 := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.v121985 (a / p) = 0 := fun x hx => by rw [x.w620740 hC.w633397 ha p0, (w066881 x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.w130503 (g1 β.1) w085608
  have w450000 : β ∉ S.v259673 → β.2.v121985 (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.w953710 hC hR g1 β w085608
    rw [if_neg hβ, add_zero, hV.w134389 hC hR _ hc] at this
    exact this.symm.trans (w726318 f1)
  generalize hk : β.2.v121985 (M.red β.1 (c • (a / p))) = k at w450000
  have w890725 : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, w487900, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, w890725, div_one]
  have w991243 : β.2.v121985 (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.w902229 hc.le w890725, β.2.w620740 hC.w633397 ((hV.w978195 hc.le).mp hc) ((hV.w978195 w890725.le).mp w890725),
      hV.w096968 w487900, β.2.w674486 hC.w633397 ((hV.w978195 w487900.le).mp w487900), (hM.par β).2.1, hk, mul_one, sub_self]
  have w702372 := (β.2.v385516 hC ((hV.w978195 u1.le).mp u1) (.inr w991243.ge)).mpr w991243
  have l1 := β.2.w424189 hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr w991243.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at w702372 l1
  have lb := b.v328374 (inv_ne_zero w702372)
  have w652651 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero w702372)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero w652651 c0), w450000, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.w098248, lb, u1, one_mul]) ?_, ?_, fun x hx => (w066881 x hx).1⟩
  · rw [Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 w652651,
      x.w620740 hC.w633397 (smul_ne_zero c0 w085608) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.w107207 hC.w633397 hC.w041664 c0, f1 x hx, x.w674486 hC.w633397 x0]
    by_cases hβ : β ∈ S.v259673
    · simp [w485342 hβ x hx]
    · simp [w450000 hβ]
  · have := β.2.w058150 hC.w633397 (β.2.w133803 hC.w041664 l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ w702372, map_one, ← hV.w867490 lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero w652651 c0)]
    field_simp

end w439130.w902588.v349236
