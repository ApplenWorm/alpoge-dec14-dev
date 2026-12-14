module

public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

namespace w883580

open Complex Metric Filter Topology

theorem w729254 {σ R : ℝ} : ball (R : ℂ) (R - σ) ⊆ {w : ℂ | σ < w.re} := by
  intro w hw
  rw [mem_ball, dist_eq] at hw
  have h := abs_re_le_norm (w - R)
  simp only [sub_re, ofReal_re] at h
  simp only [Set.mem_ofPred_eq]
  linarith [neg_abs_le (w.re - R)]

theorem w826880 {σ : ℝ} {z : ℂ} (hz : σ < z.re) :
    z ∈ ball ((z.re + z.im ^ 2 / (z.re - σ) + 1 : ℝ) : ℂ)
      (z.re + z.im ^ 2 / (z.re - σ) + 1 - σ) := by
  set a := z.re - σ with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set R : ℝ := z.re + z.im ^ 2 / a + 1 with hR
  have hb : 0 ≤ z.im ^ 2 / a := div_nonneg (sq_nonneg _) ha0.le
  have w221876 : 0 < R - σ := by rw [hR]; linarith
  rw [mem_ball, dist_eq, ← Real.sqrt_sq w221876.le, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
  rw [Complex.normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  have key : z.im ^ 2 = z.im ^ 2 / a * a := by field_simp
  nlinarith [key, sq_nonneg (z.im ^ 2 / a), mul_pos ha0 ha0]

theorem w570925 {f : ℂ → ℂ} {σ : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | σ < w.re}) :
    ∃ g : ℂ → ℂ, ∀ z : ℂ, σ < z.re → HasDerivAt g (f z) z := by
  have hopen : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const continuous_re
  set c : ℝ := σ + 1 with hc
  refine ⟨fun w => wedgeIntegral (c : ℂ) w f, fun z hz => ?_⟩
  set R : ℝ := z.re + z.im ^ 2 / (z.re - σ) + 1 with hR
  have hball := w729254 (σ := σ) (R := R)
  have hzb : z ∈ ball (R : ℂ) (R - σ) := w826880 hz
  have hfb : DifferentiableOn ℂ f (ball (R : ℂ) (R - σ)) := hf.mono hball
  have hd : HasDerivAt (fun w => wedgeIntegral (R : ℂ) w f) (f z) z :=
    hfb.isConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn hzb
  have hint : ∀ a b : ℝ, σ < a → σ < b →
      IntervalIntegrable (fun x : ℝ => f (x + (0 : ℝ) * I)) MeasureTheory.volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine hf.continuousOn.comp (by fun_prop) fun x hx => ?_
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_zero, add_zero]
    rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.1]
  have w296263 : σ < R := by
    have := hzb
    rw [mem_ball] at this
    linarith [dist_nonneg (x := z) (y := (R : ℂ))]
  refine (hd.const_add (∫ x : ℝ in c..R, f (x + (0 : ℝ) * I))).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  simp only [wedgeIntegral, ofReal_re, ofReal_im]
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (hint c R (by rw [hc]; linarith) w296263) (hint R w.re w296263 hw)]

end w883580
