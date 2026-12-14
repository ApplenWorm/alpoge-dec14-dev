module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w093610
open Metric in
theorem w502945 {G : ℂ → ℂ} {r S : ℝ} {e : ℕ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (hS : ∀ q : ℂ, ‖q‖ ≤ r → ‖q ^ e * G q‖ ≤ S) {w : ℂ} (hw : ‖w‖ ≤ r) : ‖G w‖ ≤ S / r ^ e := by
  have hd : DiffContOnCl ℂ G (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr.ne']
    exact hG.differentiableOn
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz => ?_) ?_
  · rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
    have := hS z hz.le
    rw [norm_mul, norm_pow, hz] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [closure_ball 0 hr.ne']
    simpa using hw

open Metric in
theorem w232559 {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (h0 : G 0 ≠ 0) : Real.log ‖G 0‖ ≤ circleAverage (fun z => Real.log ‖G z‖) 0 r := by
  have hG' : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  rw [hG'.circleAverage_log_norm hr.ne' h0, le_add_iff_nonneg_left]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |r|
  · apply mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG' u)
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · apply Real.log_nonneg
      rw [mem_closedBall_zero_iff, abs_of_pos hr] at hu
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
      exact hu
  · simp [hu]

theorem w486568 (Y θ : ℝ) :
    circleMap 0 (exp (-2 * π * Y)) θ =
      Function.Periodic.qParam 1 (((θ / (2 * π) : ℝ) : ℂ) + Y * Complex.I) := by
  rw [circleMap, Function.Periodic.qParam, zero_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem w677887 (M : ℕ) (τ : ℍ) :
    (w851535 M • τ).im = τ.im / ((M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp [w851535, Complex.normSq_apply]
  ring

theorem w536455 {M e : ℕ} {Y S K : ℝ} {G : ℂ → ℂ} (hM : 1 ≤ M) (hY : 0 < Y)
    (w167856 : Y ≤ 1 / (4 * (M : ℝ) ^ 2)) (hK : 1 ≤ K) (w871604 : 0 < S)
    (hmax : ∀ w : ℂ, ‖w‖ ≤ exp (-2 * π * Y) → ‖G w‖ ≤ S / exp (-2 * π * Y) ^ e)
    {τ : ℍ} (hτ : τ.im = Y) (w691869 : |M * τ.re + 1| ≤ M * Y)
    (hdom : ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (w851535 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (w851535 M • τ : ℍ))‖)
    (w713276 : G (Function.Periodic.qParam 1 τ) ≠ 0) :
    Real.log ‖G (Function.Periodic.qParam 1 τ)‖ ≤
      Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) := by
  set r := exp (-2 * π * Y) with hr
  set q := Function.Periodic.qParam 1 (τ : ℂ)
  set q' := Function.Periodic.qParam 1 ((w851535 M • τ : ℍ) : ℂ)
  have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : ‖q‖ = r := by simp [q, Function.Periodic.norm_qParam, hτ, hr]
  have hden : (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 ≤ 2 * (M : ℝ) ^ 2 * Y ^ 2 := by
    have := sq_le_sq' (abs_le.1 w691869).1 (abs_le.1 w691869).2
    rw [hτ]; nlinarith
  have w372449 : 0 < (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 := by rw [hτ]; positivity
  have w588651 : π / ((M : ℝ) ^ 2 * Y) ≤ 2 * π * (w851535 M • τ).im := by
    rw [w677887, hτ, div_le_iff₀ (by positivity)]
    rw [hτ] at hden w372449
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ w372449]
    have := pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ π)]
  have w579850 : ‖q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) := by
    simp only [q', Function.Periodic.norm_qParam, div_one, coe_im]
    apply exp_le_exp.2
    rw [neg_div]
    linarith
  have hρr : exp (-π / ((M : ℝ) ^ 2 * Y)) ≤ r := by
    rw [hr]
    apply exp_le_exp.2
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at w167856; linarith
    have h5 : 2 * π * Y ≤ π / ((M : ℝ) ^ 2 * Y) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_pos
      have w722820 : Y ≤ 1 := by nlinarith
      have w911673 : 2 * (M : ℝ) ^ 2 * Y * Y ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left w722820 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 * Y)]
      nlinarith [mul_le_mul_of_nonneg_left w911673 (by positivity : (0 : ℝ) ≤ π)]
    rw [neg_div]
    linarith
  have w493727 : ‖G q'‖ ≤ S / r ^ e := hmax q' (w579850.trans hρr)
  have w967578 : 0 < r := exp_pos _
  have w305340 : 0 < ‖G q‖ := norm_pos_iff.2 w713276
  have key : ‖G q‖ ≤ K * (exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * S / r ^ e) / r ^ e := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hq] at hdom
    have h1 : ‖q'‖ ^ e * ‖G q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * (S / r ^ e) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w579850 e) w493727 (norm_nonneg _) (by positivity)
    have h2 := (hdom.trans (mul_le_mul_of_nonneg_left h1 (by linarith)))
    rw [le_div_iff₀ (pow_pos w967578 e)]
    calc ‖G q‖ * r ^ e = r ^ e * ‖G q‖ := mul_comm _ _
      _ ≤ _ := h2
      _ = _ := by ring
  have w463900 := Real.log_le_log w305340 key
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp, hr, Real.log_exp] at w463900
  have : (e : ℝ) * (-π / ((M : ℝ) ^ 2 * Y)) = -(π * e / ((M : ℝ) ^ 2 * Y)) := by ring
  linarith

end w093610

theorem w999337 : w093610 := by
  intro M e Y S K G hM hY w167856 hK hG w736210 hS hdom
  set r := exp (-2 * π * Y) with hr
  have w967578 : 0 < r := exp_pos _
  have hmax : ∀ w : ℂ, ‖w‖ ≤ r → ‖G w‖ ≤ S / r ^ e := fun w hw => w093610.w502945 w967578 hG hS hw
  have w871604 : 0 < S := by
    have h := w736210.trans (hmax 0 (by simp [w967578.le]))
    rw [le_div_iff₀ (pow_pos w967578 e), one_mul] at h
    exact lt_of_lt_of_le (pow_pos w967578 e) h
  have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
  have w106183 : G 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  set w372209 := Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) with w524796
  set w825276 := Real.log S + 2 * π * e * Y with w777230
  set φ : ℝ → ℝ := fun θ => Real.log ‖G (circleMap 0 r θ)‖ with hφ
  have hper : Function.Periodic φ (2 * π) := fun θ => by simp only [φ, periodic_circleMap 0 r θ]
  have w825584 : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 r := by
    rw [abs_of_pos w967578]; exact Metric.sphere_subset_closedBall
  have w802455 : IntervalIntegrable φ MeasureTheory.volume 0 (2 * π) :=
    MeromorphicOn.circleIntegrable_log_norm (hG.mono w825584).meromorphicOn
  have hint : ∀ a b, IntervalIntegrable φ MeasureTheory.volume a b :=
    hper.intervalIntegrable₀ two_pi_pos.ne' w802455
  have hae : ∀ᵐ θ, G (circleMap 0 r θ) ≠ 0 := by
    have h1 : G ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) r) :=
      hG.preimage_zero_mem_codiscreteWithin w106183 (by simp [w967578.le]) (Metric.isConnected_closedBall w967578.le)
    have h3 := circleMap_preimage_codiscrete w967578.ne' (Filter.codiscreteWithin_mono w825584 h1)
    have h4 := ae_restrict_le_codiscreteWithin (μ := MeasureTheory.volume)
      MeasurableSet.univ h3
    rw [MeasureTheory.Measure.restrict_univ] at h4
    exact h4

  set a := 2 * π * (-1 / (M : ℝ) - Y) with ha
  have w675721 : 4 * π * Y ≤ 2 * π := by
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at w167856; linarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
    have w651264 : 4 * Y ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 4 * Y)]
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left w651264 pi_pos.le]
  have w130404 : circleAverage (fun z => Real.log ‖G z‖) 0 r =
      (2 * π)⁻¹ * ((∫ θ in a..a + 4 * π * Y, φ θ) + ∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) := by
    rw [circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    congr 1
    have := hper.intervalIntegral_add_eq 0 a
    rw [zero_add] at this
    exact this
  have w241377 : (∫ θ in a..a + 4 * π * Y, φ θ) ≤ 4 * π * Y * w372209 := by
    have h := intervalIntegral.integral_mono_ae_restrict (by have := pi_pos; nlinarith : a ≤ a + 4 * π * Y)
      (hint _ _) (intervalIntegrable_const (c := w372209)) ?_
    · simpa [intervalIntegral.integral_const] using h
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae hae] with θ hθ w713276
    have w190203 := w093610.w486568 Y θ
    set x := θ / (2 * π) with hx
    have w151134 : 0 < ((x : ℂ) + Y * Complex.I).im := by simp [hY]
    set τ : ℍ := ⟨_, w151134⟩
    have hq : circleMap 0 r θ = Function.Periodic.qParam 1 (τ : ℂ) := w190203
    have w795422 : τ.re = x := by simp [τ, UpperHalfPlane.re]
    have w588651 : τ.im = Y := by simp [τ, UpperHalfPlane.im]
    have hx1 : -1 / (M : ℝ) - Y ≤ x := by
      rw [hx, le_div_iff₀ two_pi_pos]; linarith [hθ.1]
    have hx2 : x ≤ -1 / (M : ℝ) + Y := by
      rw [hx, div_le_iff₀ two_pi_pos]; linarith [hθ.2]
    have w218236 : (M : ℝ) * (-1 / (M : ℝ)) = -1 := by field_simp
    have w691869 : |(M : ℝ) * τ.re + 1| ≤ M * Y := by
      rw [w795422, abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hx1 w931902.le]
      · nlinarith [mul_le_mul_of_nonneg_left hx2 w931902.le]
    have := w093610.w536455 hM hY w167856 hK w871604 hmax w588651 w691869 (hdom τ w588651 w691869) (hq ▸ w713276)
    simp only [φ]
    rw [hq]
    exact this
  have w742914 : (∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) ≤ (2 * π - 4 * π * Y) * w825276 := by
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : a + 4 * π * Y ≤ a + 2 * π)
      (hint _ _) (intervalIntegrable_const (c := w825276)) ?_
    · simpa [intervalIntegral.integral_const, show a + 2 * π - (a + 4 * π * Y) = 2 * π - 4 * π * Y by
        ring] using h
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with θ w713276
    have hn : ‖circleMap 0 r θ‖ ≤ r := by simp [abs_of_pos w967578]
    have h1 := Real.log_le_log (norm_pos_iff.2 w713276) (hmax _ hn)
    rw [Real.log_div w871604.ne' (pow_pos w967578 e).ne', Real.log_pow, hr, Real.log_exp] at h1
    simp only [φ, w825276]
    linarith
  have w513829 := (Real.log_nonneg w736210).trans (w093610.w232559 w967578 hG w106183)
  rw [w130404] at w513829
  have hsum : 0 ≤ 2 * Y * w372209 + (1 - 2 * Y) * w825276 := by
    have h2 : (2 * π)⁻¹ * (4 * π * Y * w372209 + (2 * π - 4 * π * Y) * w825276) =
        2 * Y * w372209 + (1 - 2 * Y) * w825276 := by
      field_simp
      ring
    rw [← h2]
    refine w513829.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have h1 : Y * (π * e / ((M : ℝ) ^ 2 * Y)) = π * e / (M : ℝ) ^ 2 := by field_simp
  simp only [w372209, w825276] at hsum
  linear_combination hsum - 2 * h1


end w387988
