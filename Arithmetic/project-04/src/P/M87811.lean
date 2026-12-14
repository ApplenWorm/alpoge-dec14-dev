import P.M96316

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w741815 : w594301 := by
  intro k _ rem n m Δ f C hΔ hf hC
  have hd := w946840 hΔ
  have hS : {ξ ∈ (univ : Set (v506607 n)) | MvPolynomial.eval ξ Δ ≠ 0} = {ξ | MvPolynomial.eval ξ Δ ≠ 0} := by simp
  have hw : Continuous fun ξ : v506607 n => C * (1 + w142498 ξ) ^ m :=
    continuous_const.mul ((continuous_const.add w086785).pow m)
  obtain ⟨g, hg, hgf⟩ := rem n univ (fun ξ => MvPolynomial.eval ξ Δ) f isOpen_univ
    (w247572 Δ).differentiableOn (by rw [hS, hd.closure_eq]) (by rwa [hS]) (by
      intro ξ _
      obtain ⟨b, hb⟩ := (isCompact_closedBall ξ 1).bddAbove_image hw.continuousOn
      refine ⟨1, one_pos, ?_⟩
      rw [hS]
      calc ∫⁻ z in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ‖f z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ENNReal.ofReal b := by
            refine setLIntegral_mono' (isOpen_ball.inter (w637747 Δ)).measurableSet fun z hz => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((hC z hz.2).trans (hb ⟨z, ball_subset_closedBall hz.1, rfl⟩))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top))
  rw [hS] at hgf
  have hb : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C * (1 + w142498 ξ) ^ m := fun ξ =>
    closure_minimal (t := {ξ | ‖g ξ‖ ^ 2 ≤ C * (1 + w142498 ξ) ^ m})
      (fun z hz => (congrArg (‖·‖ ^ 2) (hgf hz)).trans_le (hC z hz))
      (isClosed_le ((differentiableOn_univ.1 hg).continuous.norm.pow 2) hw) (hd ξ)
  obtain ⟨Q, hQ, w298011⟩ := w859958.w753212 (k.w357069 n univ isOpen_univ |>.1 g hg).1 hb
  exact ⟨Q, hQ, fun ξ hξ => (hgf hξ).symm.trans (w298011 ξ)⟩

end w439130.w705092.v776857
