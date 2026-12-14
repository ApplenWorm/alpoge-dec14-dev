module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

noncomputable section

namespace w920300.w400859

theorem w945652 {μ : Measure ℝ} [IsProbabilityMeasure μ] {R c s : ℝ} (hR : ∀ᵐ t ∂μ, |t| ≤ R)
    (hm : ∫ t, t ∂μ = 0) (hc : ∫ t, t ^ 2 ∂μ ≤ c ^ 2) (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂μ ≤ Real.exp (s ^ 2 * c ^ 2) := by
  have w700477 : ∀ᵐ t ∂μ, |s * t| ≤ 1 := by
    filter_upwards [hR] with t ht
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg s)) hs
  have key : ∀ᵐ t ∂μ, Real.exp (s * t) ≤ 1 + s * t + s ^ 2 * t ^ 2 := by
    filter_upwards [w700477] with t ht
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2
    nlinarith [h1]
  have hi1 : Integrable (fun t : ℝ => t) μ :=
    (integrable_const R).mono' measurable_id.aestronglyMeasurable (by
      filter_upwards [hR] with t ht
      simpa [Real.norm_eq_abs] using ht)
  have w264240 : Integrable (fun t : ℝ => t ^ 2) μ :=
    (integrable_const (R ^ 2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hR] with t ht
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2)
  have w278394 : Integrable (fun t : ℝ => Real.exp (s * t)) μ :=
    (integrable_const (Real.exp 1)).mono'
      (by fun_prop : Measurable fun t : ℝ => Real.exp (s * t)).aestronglyMeasurable (by
        filter_upwards [w700477] with t ht
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.2 (le_trans (le_abs_self _) ht))
  have ha : Integrable (fun t : ℝ => 1 + s * t) μ := (integrable_const 1).add (hi1.const_mul s)
  have hb : Integrable (fun t : ℝ => s ^ 2 * t ^ 2) μ := w264240.const_mul (s ^ 2)
  have hsum : ∫ t, (1 + s * t + s ^ 2 * t ^ 2) ∂μ = 1 + s * ∫ t, t ∂μ + s ^ 2 * ∫ t, t ^ 2 ∂μ := by
    rw [integral_add ha hb, integral_add (integrable_const 1) (hi1.const_mul s), integral_const_mul,
      integral_const_mul]
    simp
  calc ∫ t, Real.exp (s * t) ∂μ ≤ ∫ t, (1 + s * t + s ^ 2 * t ^ 2) ∂μ := integral_mono_ae w278394 (ha.add hb) key
    _ = 1 + s * ∫ t, t ∂μ + s ^ 2 * ∫ t, t ^ 2 ∂μ := hsum
    _ ≤ 1 + s ^ 2 * c ^ 2 := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg s)]
    _ ≤ Real.exp (s ^ 2 * c ^ 2) := by linarith [Real.add_one_le_exp (s ^ 2 * c ^ 2)]

end w920300.w400859
