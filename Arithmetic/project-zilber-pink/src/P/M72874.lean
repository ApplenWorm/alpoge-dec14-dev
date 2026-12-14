import Mathlib
import P.M06173

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w685815 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).re) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).re := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.reCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).re) =
      ⇑Complex.reCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem w799395 {f g : ℂ → ℂ} {f' g' z : ℂ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w * (starRingEnd ℂ) (g w)).im) z e =
      (f z * (starRingEnd ℂ) (g' * e) + (starRingEnd ℂ) (g z) * (f' * e)).im := by
  have b := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.complexToReal_fderiv
  have k := Complex.imCLM.hasFDerivAt.comp z (hf.complexToReal_fderiv.mul b)
  have e1 : (fun w => (f w * (starRingEnd ℂ) (g w)).im) =
      ⇑Complex.imCLM ∘ (f * ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g) := by
    funext w
    simp
  rw [e1, k.fderiv]
  simp

theorem w087510 {g c d e : ℂ} (w783857 : g * c = 1) :
    2 * |(d * e * c).im| ≤ |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).re| +
      |(g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e)).im| := by
  set X := d * e * c
  have k : g * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (d * e) =
      g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X) := by
    simp only [X, map_mul, map_neg, map_pow]
    linear_combination (-((starRingEnd ℂ) c * d * e)) * w783857
  have n1 : ‖g‖ * ‖c‖ = 1 := by rw [← norm_mul, w783857, norm_one]
  have w570428 : ‖g * (starRingEnd ℂ) c * (X - (starRingEnd ℂ) X)‖ = 2 * |X.im| := by
    rw [norm_mul, norm_mul, Complex.norm_conj, n1, one_mul, Complex.sub_conj, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  rw [k, ← w570428]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem w455883 {c d e : ℂ} :
    (c * (starRingEnd ℂ) (-(d * c ^ 2) * e) + (starRingEnd ℂ) c * (-(d * c ^ 2) * e)).re =
      -2 * ‖c‖ ^ 2 * (d * e * c).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, pow_two]
  ring

theorem w110546 (h0 : w847787) (a : ℂ) {z : ℂ} (hz : z ∈ w099071.v017302) (hn : v113116 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * w763186 w * (w882505 w * w882505 w))
      (w763186 z * w882505 z ^ 2 * (1 + (z - a) * w520537 * (w188036 z / 6 + 2 / 3 * (w316332 z / w137746 z)))) z := by
  obtain ⟨s0, -, -, -, w398810, -, -, -⟩ := h0.1 z hz
  have w833574 := w625088 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul w398810).fun_mul (w833574.fun_mul w833574)
  refine k.congr_deriv ?_
  have q0 : w137746 z ≠ 0 := by
    intro q
    apply hn
    simp [v113116, q]
  simp only [w882505, v113116, w731638, v153280]
  field_simp
  ring

theorem w469865 (h0 : w847787) (a : ℂ) {z : ℂ} (hz : z ∈ w099071.v017302) (hn : v113116 z ≠ 0) :
    HasDerivAt (fun w => (w - a) * w763186 w * (v153280 w - w731638 w * w882505 w))
      (w763186 z * (v153280 z - w731638 z * w882505 z) + (z - a) * w520537 * w763186 z ^ 2 *
        ((v153280 z - w731638 z * w882505 z) ^ 2 / 12 + 720 * w882505 z ^ 2)) z := by
  obtain ⟨s0, -, w620992, -, w398810, -, d3, w726233, -⟩ := h0.1 z hz
  have w833574 := w625088 h0 hz hn
  have k := (((hasDerivAt_id' z).sub_const a).fun_mul w398810).fun_mul (w726233.fun_sub (d3.fun_mul w833574))
  refine k.congr_deriv ?_
  have hc : v113116 z * w882505 z = 1 := mul_inv_cancel₀ hn
  linear_combination ((z - a) * w520537 * w763186 z ^ 2 * v113116 z * (-1 / 3 - 5 * (v113116 z * w882505 z - 1) / 12)) * hc +
    ((z - a) * w520537 * w763186 z ^ 2 * (5 / 12) * w882505 z ^ 2) * w620992

end w710860

end

end w160848.K
