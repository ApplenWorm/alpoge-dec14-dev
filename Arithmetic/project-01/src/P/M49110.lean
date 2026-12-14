import Mathlib
import P.M79220

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w122295

open Metric Filter Function Complex

noncomputable def w601100 (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem w788552 (f : ℂ → ℂ) (hper : ∀ u ∈ w099071.v017302, f (u + 1) = f u) :
    Periodic (w601100 f) 1 := by
  intro u
  have w588651 : (u + 1).im = u.im := by simp
  unfold w601100
  rw [w588651]
  split_ifs with h
  · exact hper u h
  · rfl

theorem w699057 (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ w099071.v017302) : w601100 f u = f u := by
  have h : 0 < u.im := hu
  simp [w601100, h]

theorem w878165 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f w099071.v017302) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (w601100 f) u := by
  have hopen : IsOpen w099071.v017302 := isOpen_lt continuous_const Complex.continuous_im
  have hmem : w099071.v017302 ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v w573381
  exact w699057 f w573381

theorem w572560 (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ w099071.v017302, f (u + 1) = f u)
    (hb : ∀ u ∈ w099071.v017302, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖w601100 f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := w788552 f hper
    have e1 : w601100 f (u - (⌊u.re⌋ : ℤ) * 1) = w601100 f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have w573381 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have w102225 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ w099071.v017302 := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [w573381]; exact h
    rw [w699057 f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [w102225, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [w601100, h]

end w099071.I.w122295

namespace w099071.I

open Metric Filter Function Complex w099071.I.w122295

theorem w284823 : w099071.I.w620821.w534779 := by
  intro f K hf hper hb
  have hp := w788552 f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have w306871 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (w601100 f) z := by
    filter_upwards [w306871] with z hz
    exact w878165 f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (w601100 f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using w572560 f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (w601100 f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have w094685 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases w190203 : q = 0
    · subst w190203
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have w588651 : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have w463900 : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr w190203) w094685
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero w190203
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (w878165 f hf w588651)
  · intro u hu
    rw [w099071.w048903, Periodic.eq_cuspFunction one_ne_zero hp, w699057 f hu]

end w099071.I
