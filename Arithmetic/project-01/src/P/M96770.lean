import P.M61363
import P.M13494
import P.M74732

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace w439130.w772194.w438592.w972669.w335001

open w439130.w772194 w439130.w772194.w438592.w972669.w663391
  w439130.w772194.w438592.w972669.w342610

private lemma w354950 (v : ℂ → ℝ) : Measurable fun w => w292380 v w 1 := by
  unfold w292380
  have h1 : Measurable fun w => fderiv ℝ (fderiv ℝ v) w 1 := measurable_fderiv_apply_const ℝ _ 1
  have h2 : Measurable fun w => fderiv ℝ (fderiv ℝ v) w (I • 1) := measurable_fderiv_apply_const ℝ _ _
  have e1 : Measurable fun w => fderiv ℝ (fderiv ℝ v) w 1 1 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.measurable.comp h1
  have e2 : Measurable fun w => fderiv ℝ (fderiv ℝ v) w (I • 1) (I • 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (I • (1 : ℂ))).continuous.measurable.comp h2
  exact (e1.add e2).div_const _

private def kernel (a w : ℂ) : ℝ := Real.posLog (1 / (4 * ‖w - a‖))

private lemma w066184 : Measurable fun p : ℂ × ℂ => kernel p.1 p.2 := by
  unfold kernel
  rw [Real.posLog_def]
  fun_prop

private lemma w784850 (a : ℂ) : Measurable (kernel a) := by
  unfold kernel
  rw [Real.posLog_def]
  fun_prop

private lemma w257212 (a w : ℂ) : 0 ≤ kernel a w := Real.posLog_nonneg

private lemma w506772 (a w : ℂ) : Real.exp (kernel a w) - 1 ≤ 1 / (4 * ‖w - a‖) := by
  unfold kernel
  set x := 1 / (4 * ‖w - a‖)
  have hx : 0 ≤ x := by positivity
  show Real.exp (max 0 (Real.log x)) - 1 ≤ x
  rcases le_or_gt x 1 with h | h
  · have : Real.log x ≤ 0 := Real.log_nonpos hx h
    rw [max_eq_left this, Real.exp_zero]
    linarith
  · have : 0 ≤ Real.log x := Real.log_nonneg h.le
    simp only [max_eq_right this, Real.exp_log (by linarith : 0 < x)]
    linarith

private lemma w837584 (a w : ℂ) : Real.log ((1 / 4) / ‖w - a‖) ≤ kernel a w := by
  unfold kernel
  rw [Real.posLog_def]
  have : (1 / 4 : ℝ) / ‖w - a‖ = 1 / (4 * ‖w - a‖) := by rw [div_div]
  rw [this]
  exact le_max_right _ _

private lemma w850589 :
    ∫⁻ z in ball (0 : ℂ) 3, ENNReal.ofReal (1 / (4 * ‖z‖)) < ⊤ := by
  have hint : IntegrableOn (fun z : ℂ => 1 / (4 * ‖z‖)) (ball (0 : ℂ) 3) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1 / 4) (α := 1) ?_ ?_ ?_ ?_
    · simp
    · simp
    · refine Eventually.of_forall fun z => ?_
      rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [one_div, mul_inv, one_div]
    · exact (by fun_prop : Measurable fun z : ℂ => 1 / (4 * ‖z‖)).aestronglyMeasurable
  exact hint.lintegral_lt_top

theorem w381721 (hL : w566298) (hG : w010338) : ∃ κ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ v : ℂ → ℝ, (∀ z ∈ ball (0 : ℂ) (3 / 2), ContDiffAt ℝ 2 v z ∧ 0 ≤ w292380 v z 1 ∧ v z ≤ 0) → -κ ≤ v 0 →
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-v z)) ≤ C := by
  set κ : ℝ := Real.log (16 / 15) with w493070
  have hκ : 0 < κ := Real.log_pos (by norm_num)
  set B : ℝ≥0∞ := ∫⁻ z in ball (0 : ℂ) 3, ENNReal.ofReal (1 / (4 * ‖z‖))
  have hB : B < ⊤ := w850589
  refine ⟨κ, hκ, ENNReal.ofReal (Real.exp (25 * κ)) * (volume (ball (0 : ℂ) 1) + B), ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, hB.ne⟩)
  intro v w573381 w961853
  set d : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (2 / Real.pi * w292380 v w 1)
  have hdm : Measurable d := ENNReal.measurable_ofReal.comp ((w354950 v).const_mul _)
  set μ : Measure ℂ := (volume.restrict (ball (0 : ℂ) (5 / 4))).withDensity d with hμ
  have w749115 : μ univ ≤ 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (w140167 hL hG w573381 w961853).trans ?_
    rw [← w493070, div_self hκ.ne']
    simp
  have hint : ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ w, g w ∂μ = ∫⁻ w in ball (0 : ℂ) (5 / 4), d w * g w := fun g hg => by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hdm hg]
    rfl
  set G : ℂ → ℝ≥0∞ := fun a => ∫⁻ w, ENNReal.ofReal (Real.exp (kernel a w) - 1) ∂μ with hG'
  have w167635 : ∀ a ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (Real.exp (-v a)) ≤ ENNReal.ofReal (Real.exp (25 * κ)) * (1 + G a) := by
    intro a ha
    have w169742 : Measurable (kernel a) := w784850 a
    set P := ∫⁻ w, ENNReal.ofReal (kernel a w) ∂μ with w799076
    have hP : ∫⁻ w in ball a (1 / 4), ENNReal.ofReal (Real.log ((1 / 4) / ‖w - a‖)) *
        ENNReal.ofReal (2 / Real.pi * w292380 v w 1) ≤ P := by
      rw [w799076, hint (fun w => ENNReal.ofReal (kernel a w)) (ENNReal.measurable_ofReal.comp w169742)]
      have hsub : ball a (1 / 4) ⊆ ball (0 : ℂ) (5 / 4) := by
        intro w hw
        rw [mem_ball, dist_zero_right] at *
        rw [dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - a) + a‖ := by ring_nf
          _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
          _ < 1 / 4 + 1 := add_lt_add hw ha
          _ = 5 / 4 := by norm_num
      refine le_trans ?_ (lintegral_mono_set hsub)
      refine lintegral_mono fun w => ?_
      rw [mul_comm]
      gcongr
      exact w837584 a w
    have h1 := (w409369 hL hG w573381 w961853 ha).trans (add_le_add le_rfl hP)
    by_cases w462405 : P = ⊤
    · have : G a = ⊤ := by
        refine eq_top_iff.2 (w462405 ▸ lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_)
        linarith [Real.add_one_le_exp (kernel a w)]
      rw [this, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
      exact le_top
    · have w513829 := w106918 μ w749115 w169742 (w257212 a) w462405
      have h2 : -v a ≤ 25 * κ + P.toReal := by
        have : ENNReal.ofReal (-v a) ≤ ENNReal.ofReal (25 * κ + P.toReal) := by
          rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal w462405,
            ENNReal.ofReal_mul (by norm_num)]
          simpa using h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
      calc ENNReal.ofReal (Real.exp (-v a)) ≤ ENNReal.ofReal (Real.exp (25 * κ + P.toReal)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)
        _ = ENNReal.ofReal (Real.exp (25 * κ)) * ENNReal.ofReal (Real.exp P.toReal) := by
            rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ _ := by gcongr
  have w075897 : ∫⁻ a in ball (0 : ℂ) 1, G a ≤ B := by
    have hmeas : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (Real.exp (kernel p.1 p.2) - 1) :=
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp w066184).sub_const 1)
    have hswap : ∫⁻ a in ball (0 : ℂ) 1, G a =
        ∫⁻ w, (∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1)) ∂μ :=
      by
        simp only [hG']
        exact lintegral_lintegral_swap (f := fun a w => ENNReal.ofReal (Real.exp (kernel a w) - 1))
          hmeas.aemeasurable
    rw [hswap]
    have w660186 : ∀ w ∈ ball (0 : ℂ) (5 / 4),
        ∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1) ≤ B := by
      intro w hw
      set H : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 3).indicator fun z => ENNReal.ofReal (1 / (4 * ‖z‖))
      have w403411 : Measurable H := (by fun_prop : Measurable fun z : ℂ =>
        ENNReal.ofReal (1 / (4 * ‖z‖))).indicator measurableSet_ball
      calc ∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1)
          ≤ ∫⁻ a in ball (0 : ℂ) 1, H (w - a) := by
            refine setLIntegral_mono' measurableSet_ball fun a ha => ?_
            have hwa : w - a ∈ ball (0 : ℂ) 3 := by
              rw [mem_ball, dist_zero_right] at *
              calc ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le _ _
                _ < 5 / 4 + 1 := add_lt_add hw ha
                _ ≤ 3 := by norm_num
            simp only [H, indicator_of_mem hwa]
            exact ENNReal.ofReal_le_ofReal (w506772 a w)
        _ ≤ ∫⁻ a, H (w - a) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z, H z := lintegral_sub_left_eq_self H w
        _ = B := lintegral_indicator measurableSet_ball _
    calc ∫⁻ w, (∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1)) ∂μ
        = ∫⁻ w in ball (0 : ℂ) (5 / 4), d w *
            ∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1) := by
          refine hint (fun w => ∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (kernel a w) - 1)) ?_
          exact hmeas.lintegral_prod_left'
        _ ≤ ∫⁻ w in ball (0 : ℂ) (5 / 4), d w * B :=
          setLIntegral_mono' measurableSet_ball fun w hw => by gcongr; exact w660186 w hw
        _ = (∫⁻ w in ball (0 : ℂ) (5 / 4), d w) * B := lintegral_mul_const _ hdm
        _ ≤ 1 * B := by
          gcongr
          have := w749115
          rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
        _ = B := one_mul B
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (-v z))
      ≤ ∫⁻ a in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (25 * κ)) * (1 + G a) :=
        setLIntegral_mono' measurableSet_ball w167635
    _ = ENNReal.ofReal (Real.exp (25 * κ)) * ∫⁻ a in ball (0 : ℂ) 1, (1 + G a) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (25 * κ)) * (volume (ball (0 : ℂ) 1) + ∫⁻ a in ball (0 : ℂ) 1, G a) := by
        rw [lintegral_add_left measurable_const]
        simp
    _ ≤ _ := by gcongr

end w439130.w772194.w438592.w972669.w335001
