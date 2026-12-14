import Mathlib
import P.M33870
import P.M20871

namespace v648205

open Complex

namespace v481545

theorem w623977 {f g : ℕ → ℂ} (hf1 : f 1 = 1)
    (hf : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) (hg : ∀ s : ℂ, 1 < s.re → LSeriesSummable g s)
    (hconv : ∀ n : ℕ, ∑ d ∈ n.divisors, g d * f (n / d) = f n * (Real.log n : ℂ))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries f s = exp (LSeries (fun n ↦ g n / (Real.log n : ℂ)) s) ∧
      -deriv (LSeries f) s / LSeries f s = LSeries g s := by
  set h : ℕ → ℂ := fun n ↦ g n / (Real.log n : ℂ) with hh
  have hg1 : g 1 = 0 := by simpa [hf1] using hconv 1
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w800729 : ∀ z : ℂ, 1 < z.re → LSeriesSummable h z := by
    intro z hz
    have w101753 := (hg z hz).norm.div_const (Real.log 2)
    refine Summable.of_norm_bounded w101753 fun n ↦ ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with w143865
    · simp
    · rw [div_right_comm]
      gcongr
      rcases lt_or_ge n 2 with hn2 | hn2
      · have : n = 1 := by omega
        subst this
        simp [hh]
        positivity
      · have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
        have hpos : 0 < Real.log n := lt_of_lt_of_le w203211 hln
        simp only [hh, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        exact div_le_div_of_nonneg_left (norm_nonneg _) w203211 hln
  have habs : ∀ {F : ℕ → ℂ}, (∀ z : ℂ, 1 < z.re → LSeriesSummable F z) →
      ∀ z : ℂ, 1 < z.re → LSeries.abscissaOfAbsConv F < z.re := by
    intro F hF z hz
    have h1 : LSeries.abscissaOfAbsConv F ≤ ((1 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ hF y (by simpa using hy)
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hz)
  have hlm : ∀ z : ℂ, 1 < z.re → LSeries (LSeries.logMul f) z = LSeries g z * LSeries f z := by
    intro z hz
    rw [← LSeries_convolution' (hg z hz) (hf z hz)]
    refine LSeries_congr (fun {n} _ ↦ ?_) z
    rw [LSeries.convolution_def]
    simp only [LSeries.logMul]
    rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ g a * f b), hconv n, ← Complex.natCast_log]
    ring
  have hlh : ∀ z : ℂ, LSeries (LSeries.logMul h) z = LSeries g z := by
    intro z
    refine LSeries_congr (fun {n} hn ↦ ?_) z
    simp only [LSeries.logMul, hh]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [hg1]
    · have hpos : (Real.log n : ℂ) ≠ 0 := by
        have : 1 < n := by omega
        exact_mod_cast (Real.log_pos (by exact_mod_cast this)).ne'
      rw [← Complex.natCast_log]
      field_simp
  set U : Set ℂ := {z | 1 < z.re} with hU
  have w197245 : ∀ z ∈ U, HasDerivAt (fun w ↦ LSeries f w * exp (-LSeries h w)) 0 z := by
    intro z hz
    have h1 := LSeries_hasDerivAt (habs hf z hz)
    have h2 := (LSeries_hasDerivAt (habs w800729 z hz)).neg.cexp
    convert h1.mul h2 using 1
    rw [hlm z hz, hlh z]
    ring
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  have hconst : ∀ z ∈ U, LSeries f z * exp (-LSeries h z) = LSeries f 2 * exp (-LSeries h 2) :=
    fun z hz ↦ hUo.is_const_of_deriv_eq_zero hUc
      (fun w hw ↦ (w197245 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (w197245 w hw).deriv) hz (by simp [hU])
  have hlim : Filter.Tendsto (fun x : ℝ ↦ LSeries f x * exp (-LSeries h x)) Filter.atTop
      (nhds (f 1 * exp (-h 1))) := by
    have hf' := LSeries.tendsto_atTop (lt_of_lt_of_le (habs hf 2 (by norm_num)) le_top)
    have hh' := LSeries.tendsto_atTop (lt_of_lt_of_le (habs w800729 2 (by norm_num)) le_top)
    exact hf'.mul hh'.neg.cexp
  have w602443 : Filter.Tendsto (fun x : ℝ ↦ LSeries f x * exp (-LSeries h x)) Filter.atTop
      (nhds (LSeries f 2 * exp (-LSeries h 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hconst x (by simpa [hU] using hx)).symm
  have w313712 : LSeries f 2 * exp (-LSeries h 2) = 1 := by
    have := tendsto_nhds_unique w602443 hlim
    rw [this]
    simp [hf1, hh]
  have w137697 : LSeries f s = exp (LSeries h s) := by
    have := (hconst s hs).trans w313712
    rw [Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at this
    exact this
  refine ⟨w137697, ?_⟩
  have w713276 : LSeries f s ≠ 0 := w137697 ▸ Complex.exp_ne_zero _
  rw [LSeries_deriv (habs hf s hs), hlm s hs]
  field_simp

end v481545

end v648205
