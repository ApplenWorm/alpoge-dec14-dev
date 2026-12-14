module
public import P.M26446

@[expose] public section

namespace w387988

open Real UpperHalfPlane

theorem w561550 (r S : ℝ) (hr : 0 < r) (φ : ℂ → ℂ) (P : PowerSeries ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall 0 r)) (hS : ∀ q : ℂ, ‖q‖ ≤ r → ‖φ q‖ ≤ S)
    (hP : ∀ᶠ q in nhds (0 : ℂ), HasSum (fun j : ℕ => PowerSeries.coeff j P * q ^ j) (φ q)) (j : ℕ) :
    ‖PowerSeries.coeff j P‖ ≤ S / r ^ j := by
  have hdiff : DifferentiableOn ℂ φ (Metric.closedBall 0 r) := hφ.differentiableOn
  have h1 : HasFPowerSeriesAt φ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n P) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hP] with q hq
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hq
  have h2 : HasFPowerSeriesAt φ (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
    have := Complex.hasSum_taylorSeries_on_ball (hdiff.mono Metric.ball_subset_closedBall)
      (by simpa using hq)
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, mul_left_comm]
      using this
  have hcoeff : PowerSeries.coeff j P = (j.factorial : ℂ)⁻¹ * iteratedDeriv j φ 0 := by
    have := congrArg (fun p ↦ FormalMultilinearSeries.coeff p j)
      (h1.eq_formalMultilinearSeries h2)
    simpa [FormalMultilinearSeries.coeff_ofScalars] using this
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hdiff.diffContOnCl_ball subset_rfl) fun z hz ↦ hS z (mem_sphere_zero_iff_norm.mp hz).le
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [hcoeff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j φ 0‖
      ≤ (j.factorial : ℝ)⁻¹ * (j.factorial * S / r ^ j) := by gcongr
    _ = S / r ^ j := by field_simp

end w387988
