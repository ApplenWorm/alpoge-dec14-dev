module

public import P.M05692

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

open scoped Interval

theorem w444131 {z : ℂ} {u T R : ℝ} (hu0 : 0 ≤ u) (w070823 : u ≤ T) (hz : ‖z‖ ≤ R) :
    ‖cexp (z * u)‖ ≤ Real.exp (R * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (z * u).re = z.re * u := by simp
  rw [h1]
  have h2 : z.re ≤ R := (Complex.re_le_norm z).trans hz
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hu0, mul_nonneg hR (sub_nonneg.mpr w070823)]

theorem w935433 {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc 0 T, |F u| ≤ M) : Differentiable ℂ (w293982 T F) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 with w726349
  have w115941 : Measurable fun u : ℝ => (F u : ℂ) := Complex.measurable_ofReal.comp hm
  have w940164 : ∀ z : ℂ, Continuous fun u : ℝ => cexp (z * u) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * cexp (z * u))
      (volume.restrict (Ι 0 T)) := fun z =>
    (w115941.mul (w940164 z).measurable).aestronglyMeasurable
  have w349200 : AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * (cexp (z₀ * u) * u))
      (volume.restrict (Ι 0 T)) :=
    (w115941.mul ((w940164 z₀).mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have w418320 : Ι 0 T = Set.Ioc 0 T := Set.uIoc_of_le hT
  have w700477 : ∀ u ∈ Ι 0 T, ∀ z ∈ Metric.ball z₀ 1,
      ‖(F u : ℂ) * (cexp (z * u) * u)‖ ≤ M * Real.exp (R * T) * T := by
    intro u hu z hz
    rw [w418320] at hu
    have hz' : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := w444131 hu.1.le hu.2 hz'
    have w646646 : 0 ≤ M := (abs_nonneg _).trans hF
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu.1]
    calc |F u| * (‖cexp (z * u)‖ * u) ≤ M * (Real.exp (R * T) * T) := by
          exact mul_le_mul hF (mul_le_mul he hu.2 hu.1.le (Real.exp_pos _).le)
            (mul_nonneg (norm_nonneg _) hu.1.le) w646646
      _ = M * Real.exp (R * T) * T := by ring
  have hint : IntervalIntegrable (fun u : ℝ => (F u : ℂ) * cexp (z₀ * u)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M * Real.exp (R * T))
      intervalIntegrable_const (hmeas z₀) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => ?_)
    rw [w418320] at hu
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := w444131 (z := z₀) (R := R) hu.1.le hu.2 (by rw [w726349]; linarith)
    have w646646 : 0 ≤ M := (abs_nonneg _).trans hF
    change ‖(F u : ℂ) * cexp (z₀ * u)‖ ≤ M * Real.exp (R * T)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hF he (norm_nonneg _) w646646
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => (F u : ℂ) * cexp (z * u)) (F' := fun z u => (F u : ℂ) * (cexp (z * u) * u))
    (x₀ := z₀) (bound := fun _ => M * Real.exp (R * T) * T)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas) hint w349200
    (Eventually.of_forall fun u hu z hz => w700477 u hu z hz) intervalIntegrable_const
    (Eventually.of_forall fun u _ z _ => by
      have := (((hasDerivAt_id z).mul_const (u : ℂ)).cexp).const_mul (F u : ℂ)
      simpa using this)
  exact h.2.differentiableAt

end w920300.w637037
