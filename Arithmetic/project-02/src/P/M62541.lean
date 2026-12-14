import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w795922 {r d : ℝ} (hr : 0 < r) (z : ℂ) (hz : z ≠ 0) (w579870 : 0 ≤ d)
    (w469865 : d ≤ 2) : (max ‖z‖ r)⁻¹ ^ 2 ≤ r ^ (-d) * ‖z‖ ^ (d - 2) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hm : 0 < max ‖z‖ r := lt_max_of_lt_right hr
  have e : (max ‖z‖ r)⁻¹ ^ 2 = (max ‖z‖ r) ^ (-d) * (max ‖z‖ r) ^ (d - 2) := by
    rw [← Real.rpow_add hm, show -d + (d - 2) = -(2 : ℝ) by ring, Real.rpow_neg hm.le, inv_pow,
      Real.rpow_two]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by linarith))
    (Real.rpow_le_rpow_of_nonpos hzpos (le_max_left _ _) (by linarith))
    (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hr.le _)

theorem w078252 : w417815 := by
  intro _ N δ hδ
  obtain ⟨d, w579870, w110546, w256083⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ δ :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, min_le_left _ _⟩
  have gmeas : Measurable fun z : ℂ => ‖z‖ ^ (d - 2) := measurable_norm.pow_const _
  have w439874 : MeasureTheory.IntegrableOn (fun z : ℂ => ‖z‖ ^ (d - 2))
      (Metric.ball (0 : ℂ) (|N| + 1)) := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 - d)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; push_cast; linarith) ?_ gmeas.aestronglyMeasurable
    refine MeasureTheory.ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul, neg_sub]
  refine ⟨∫ z in Metric.ball (0 : ℂ) (|N| + 1), ‖z‖ ^ (d - 2), fun r hr => ?_⟩
  have c0 : 0 ≤ ∫ z in Metric.ball (0 : ℂ) (|N| + 1), ‖z‖ ^ (d - 2) :=
    MeasureTheory.setIntegral_nonneg measurableSet_ball
      (fun z _ => Real.rpow_nonneg (norm_nonneg z) _)
  have w713276 : ∀ᵐ z ∂(MeasureTheory.volume : MeasureTheory.Measure ℂ), z ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  calc ∫⁻ z in Metric.closedBall (0 : ℂ) N, ENNReal.ofReal ((max ‖z‖ r)⁻¹ ^ 2)
      ≤ ∫⁻ z in Metric.closedBall (0 : ℂ) N,
          ENNReal.ofReal (r ^ (-d)) * ENNReal.ofReal (‖z‖ ^ (d - 2)) := by
        refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_ae ?_)
        filter_upwards [w713276] with z hz
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        exact ENNReal.ofReal_le_ofReal (w795922 hr z hz w579870.le (by linarith))
    _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) (|N| + 1),
          ENNReal.ofReal (r ^ (-d)) * ENNReal.ofReal (‖z‖ ^ (d - 2)) :=
        MeasureTheory.lintegral_mono_set
          (Metric.closedBall_subset_ball (by linarith [le_abs_self N]))
    _ = ENNReal.ofReal (r ^ (-d) * ∫ z in Metric.ball (0 : ℂ) (|N| + 1), ‖z‖ ^ (d - 2)) := by
        rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal w439874
            (MeasureTheory.ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ c0
        calc r ^ (-d) = r⁻¹ ^ d := by rw [Real.rpow_neg hr.le, Real.inv_rpow hr.le]
          _ ≤ (max 1 r⁻¹) ^ d :=
            Real.rpow_le_rpow (inv_nonneg.mpr hr.le) (le_max_right _ _) w579870.le
          _ ≤ (max 1 r⁻¹) ^ δ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) w256083

end w439130.w285463.v861911
