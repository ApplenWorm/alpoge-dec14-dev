import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace w439130.w772194.w438592.w972669.w132074

open w439130.w772194

private lemma w633718 (f : ℂ → ℝ) (y : ℂ) (r : ℝ) : w292380 f y (r : ℂ) = r ^ 2 * w292380 f y 1 := by
  have h2 : I • (r : ℂ) = r • (I • (1 : ℂ)) := by simp [mul_comm]
  have h1 : (r : ℂ) = r • (1 : ℂ) := by simp
  unfold w292380
  rw [h2, h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w207930 {v : ℂ → ℝ} {w : ℂ} (w573381 : ContDiffAt ℝ 2 v w) :
    ContinuousAt (fun x => w292380 v x 1) w := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) w := w573381.fderiv_right (by norm_num)
  have h0 : ContinuousAt (fderiv ℝ (fderiv ℝ v)) w :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  unfold w292380
  fun_prop

private lemma w044193 (v : ℂ → ℝ) : Measurable (fun x => w292380 v x 1) := by
  unfold w292380
  have h := measurable_fderiv ℝ (fderiv ℝ v)
  have hc : Continuous (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => (L 1 1 + L (I • 1) (I • 1)) / 4) := by fun_prop
  exact hc.measurable.comp h

theorem w203716 (hL : w566298) (hG : w010338) {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (w573381 : ∀ z ∈ closedBall c ρ, ContDiffAt ℝ 2 v z)
    (w052155 : ∀ z ∈ closedBall c ρ, 0 ≤ w292380 v z 1) :
    0 ≤ Real.circleAverage v c ρ - v c ∧
    ENNReal.ofReal (Real.circleAverage v c ρ - v c) = ∫⁻ w in ball c ρ,
      ENNReal.ofReal (Real.log (ρ / ‖w - c‖)) * ENNReal.ofReal (2 / Real.pi * w292380 v w 1) := by
  set g : ℂ → ℂ := fun z => (ρ : ℂ) * z + c with hg
  set u : ℂ → ℝ := fun z => v (g z) with hu
  have hgmem : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ closedBall c ρ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, hg]
    simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hgd : ∀ z, HasDerivAt g (ρ : ℂ) z := fun z => by
    have := ((hasDerivAt_id z).const_mul (ρ : ℂ)).add_const c
    rw [mul_one] at this
    exact this
  have hgf : ∀ z, fderiv ℂ g z 1 = ρ := fun z => by
    rw [(hgd z).hasFDerivAt.fderiv]; simp
  have hga : ∀ z, AnalyticAt ℂ g z := fun z =>
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have w783857 : ContDiff ℝ 2 g := by
    have : ContDiff ℂ 2 g := (contDiff_const.mul contDiff_id).add contDiff_const
    exact this.restrict_scalars ℝ
  have hlu : ∀ z ∈ closedBall (0 : ℂ) 1, w292380 u z 1 = ρ ^ 2 * w292380 v (g z) 1 := by
    intro z hz
    have := hL.2.1 ℂ ℂ v g z 1 (w573381 _ (hgmem z hz)) (hga z)
    rw [show u = v ∘ g from rfl, this, hgf, w633718]
  have huc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z := fun z hz =>
    (w573381 _ (hgmem z hz)).comp z w783857.contDiffAt
  have w513829 := hG.1 u huc
  have hca : Real.circleAverage u 0 1 = Real.circleAverage v c ρ :=
    (Real.circleAverage_eq_circleAverage_zero_one).symm
  have hu0 : u 0 = v c := by simp [hu, hg]
  rw [hca, hu0] at w513829
  set k : ℂ → ℝ := fun w => Real.log (ρ / ‖w - c‖) * (2 / Real.pi * w292380 v w 1) with hk
  have w823810 : ∀ w ∈ closedBall c ρ, 0 ≤ Real.log (ρ / ‖w - c‖) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rcases eq_or_lt_of_le (norm_nonneg (w - c)) with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hw)
  have w532320 : ∀ w ∈ ball c ρ, 0 ≤ k w := fun w hw =>
    mul_nonneg (w823810 w (ball_subset_closedBall hw))
      (mul_nonneg (by positivity) (w052155 w (ball_subset_closedBall hw)))
  have hmp := measurePreserving_add_left (volume : Measure ℂ) c
  have w246726 : MeasurableEmbedding (fun x : ℂ => c + x) := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hpre : (fun x : ℂ => c + x) ⁻¹' ball c ρ = ball 0 ρ := by
    ext x; simp [dist_eq_norm]
  have w036682 : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * w292380 u z 1 = ∫ w in ball c ρ, k w := by
    have h1 : ∀ z ∈ ball (0 : ℂ) 1,
        2 / Real.pi * (-Real.log ‖z‖) * w292380 u z 1 = ρ ^ 2 * k (c + ρ • z) := by
      intro z hz
      rw [hlu z (ball_subset_closedBall hz)]
      have w101753 : g z = c + ρ • z := by simp [hg, Complex.real_smul, add_comm]
      have hn : ‖c + ρ • z - c‖ = ρ * ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      simp only [hk, hn, w101753]
      rw [div_mul_cancel_left₀ hρ.ne', Real.log_inv]
      ring
    rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
      Measure.setIntegral_comp_smul_of_pos volume (fun x => k (c + x)) (ball 0 1) hρ,
      smul_unitBall_of_pos hρ, Complex.finrank_real_complex]
    have w592256 : ∫ x in ball (0 : ℂ) ρ, k (c + x) = ∫ w in ball c ρ, k w := by
      rw [← hmp.setIntegral_preimage_emb w246726 k (ball c ρ), hpre]
    rw [w592256, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [w036682] at w513829
  have hmeas : Measurable k := by
    apply Measurable.mul
    · exact Real.measurable_log.comp (measurable_const.div (measurable_norm.comp (measurable_id.sub measurable_const)))
    · exact measurable_const.mul (w044193 v)
  obtain ⟨M, hM⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
    (fun w hw => (w207930 (w573381 w hw)).continuousWithinAt)
  have w778764 : IntegrableOn k (ball c ρ) := by
    rw [← hmp.integrableOn_comp_preimage w246726, hpre]
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (by simp) (α := 1) (C := ρ * (2 / Real.pi * M))
      (by simp) ?_ (hmeas.comp w246726.measurable).aestronglyMeasurable
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
    have hx' : c + x ∈ closedBall c ρ := by
      rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_eq_norm]; simpa using hx.le
    have hlg := w823810 _ hx'
    simp only [Function.comp, hk, add_sub_cancel_left, Real.rpow_neg_one] at hlg ⊢
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hlg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have hM' := hM _ hx'
    rw [Real.norm_eq_abs] at hM'
    have w646646 : 0 ≤ M := (abs_nonneg _).trans hM'
    rcases eq_or_lt_of_le (norm_nonneg x) with h | h
    · rw [← h, div_zero, Real.log_zero]; simp
    · have hl : Real.log (ρ / ‖x‖) ≤ ρ * ‖x‖⁻¹ := by
        have := Real.log_le_sub_one_of_pos (div_pos hρ h)
        rw [div_eq_mul_inv] at this ⊢; linarith
      calc Real.log (ρ / ‖x‖) * (2 / Real.pi * |w292380 v (c + x) 1|)
          ≤ ρ * ‖x‖⁻¹ * (2 / Real.pi * M) := by
            apply mul_le_mul hl (mul_le_mul_of_nonneg_left hM' (by positivity)) (by positivity)
              (by positivity)
        _ = ρ * (2 / Real.pi * M) * ‖x‖⁻¹ := by ring
  have hnn : 0 ≤ᵐ[volume.restrict (ball c ρ)] k :=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall w532320)
  refine ⟨w513829 ▸ setIntegral_nonneg measurableSet_ball w532320, ?_⟩
  rw [w513829, ofReal_integral_eq_lintegral_ofReal w778764 hnn]
  refine setLIntegral_congr_fun measurableSet_ball (fun w hw => ?_)
  exact ENNReal.ofReal_mul (w823810 w (ball_subset_closedBall hw))

end w439130.w772194.w438592.w972669.w132074
