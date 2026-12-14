module
public import P.M72242

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real Filter Topology Function.Periodic
open scoped MatrixGroups Manifold

private lemma w989187 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : w166815 p A f φ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun n => ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n := by
  set c : ℝ := (‖t‖ + 1) / 2 with hc
  have w846707 : 0 ≤ ‖t‖ := norm_nonneg t
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc]; linarith
  have htc : ‖t‖ < c := by rw [hc]; linarith
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set y : ℝ := -(p : ℝ) * Real.log c / (2 * π) with hy
  have hy0 : 0 < y := by
    have w463900 := Real.log_neg hc0 hc1
    rw [hy]
    apply div_pos _ (by positivity)
    nlinarith
  let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy0⟩
  have hq : ‖qParam p (τ : ℂ)‖ = c := by
    rw [norm_qParam]
    have w588651 : im (τ : ℂ) = y := by simp [τ]
    rw [w588651, hy]
    rw [show -2 * π * (-(p : ℝ) * Real.log c / (2 * π)) / p = Real.log c by
      field_simp]
    exact Real.exp_log hc0
  have hlim : Tendsto (fun n => ‖PowerSeries.coeff n φ‖ * c ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (h τ).summable.tendsto_atTop_zero
    simpa only [norm_mul, norm_pow, hq] using h0
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (div_nonneg w846707 hc0.le) ((div_lt_one hc0).mpr htc)) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n
      = (‖PowerSeries.coeff n φ‖ * c ^ n) * (‖t‖ / c) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hc0.ne']
    _ ≤ 1 * (‖t‖ / c) ^ n := by gcongr
    _ = (‖t‖ / c) ^ n := one_mul _

private noncomputable def w733476 (φ : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n φ

private lemma w680412 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : w166815 p A f φ) : 1 ≤ (w733476 φ).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (w733476 φ).le_radius_of_summable_norm ?_
  have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    exact_mod_cast hr
  have hs := w989187 hp h hr1
  rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq] at hs
  simpa only [w733476, FormalMultilinearSeries.ofScalars_norm] using hs

private lemma w966012 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (h : w166815 p A f φ) :
    HasFPowerSeriesOnBall (w733476 φ).sum (w733476 φ) 0 1 :=
  ((w733476 φ).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (w680412 hp h))).mono zero_lt_one
    (w680412 hp h)

private lemma w708819 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : w166815 p A f φ) (τ : ℍ) :
    (w733476 φ).sum (qParam p (τ : ℂ)) = qParam p (τ : ℂ) ^ A * f τ := by
  have e : (w733476 φ).sum (qParam p (τ : ℂ)) =
      ∑' n, PowerSeries.coeff n φ • qParam p (τ : ℂ) ^ n :=
    FormalMultilinearSeries.ofScalars_sum_eq _ _
  rw [e]
  simp only [smul_eq_mul]
  exact (h τ).tsum_eq

theorem w166815.w634477 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : w166815 p A f φ) : MDiff f := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hg := (w966012 hp h).differentiableOn
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hF : DifferentiableOn ℂ
      (fun z => (w733476 φ).sum (qParam p z) / qParam p z ^ A) {z | 0 < z.im} := by
    intro z hz
    have hmem : qParam (p : ℝ) z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact norm_qParam_lt_one hp' hz
    have w101753 : DifferentiableAt ℂ (w733476 φ).sum (qParam (p : ℝ) z) :=
      (hg _ hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
    exact ((w101753.comp z (hq z)).div ((hq z).pow A)
      (pow_ne_zero _ (qParam_ne_zero z))).differentiableWithinAt
  refine hF.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  have e := w708819 h ⟨z, hz'⟩
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz']
  rw [eq_div_iff (pow_ne_zero _ (qParam_ne_zero _))]
  rw [mul_comm]
  exact e.symm

theorem w166815.v633342 {p A : ℕ} {f : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hφ : w166815 p A f φ) (hψ : w166815 p A f ψ) : φ = ψ := by
  have h1 := w966012 hp hφ
  have h2 := w966012 hp hψ
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have w763468 : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → (w733476 φ).sum t = (w733476 ψ).sum t := by
    intro t w846707 w038255
    have w588651 : 0 < (invQParam (p : ℝ) t).im := by
      rw [im_invQParam]
      have w463900 : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr w846707) w038255
      have : -(p : ℝ) / (2 * π) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      nlinarith
    have hq : qParam (p : ℝ) (invQParam (p : ℝ) t) = t := qParam_right_inv hp'.ne' w846707
    have e1 := w708819 hφ ⟨_, w588651⟩
    have e2 := w708819 hψ ⟨_, w588651⟩
    simp only [hq] at e1 e2
    rw [e1, e2]
  have w166862 : (w733476 φ).sum =ᶠ[𝓝[≠] 0] (w733476 ψ).sum := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht w038255
    exact w763468 t ht (by simpa using w038255)
  have h0 : (w733476 φ).sum 0 = (w733476 ψ).sum 0 :=
    tendsto_nhds_unique
      ((h1.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' w166862)
      (h2.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have w000881 := eventuallyEq_nhds_of_eventuallyEq_nhdsNE w166862 h0
  have w427690 : w733476 φ = w733476 ψ :=
    (h1.hasFPowerSeriesAt.congr w000881).eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ w427690
  ext n
  exact congr_fun hc n

end w387988
