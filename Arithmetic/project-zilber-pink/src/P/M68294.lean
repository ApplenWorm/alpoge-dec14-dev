import Mathlib
import P.M72874

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem v859285 (e : ℂ) : (-(w520537 / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(w520537 / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (w520537 / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [w520537]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem v115716 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) :
    w763186 z ≠ 0 ∧ w137746 z ≠ 0 ∧ v113116 z ≠ 0 ∧ v113116 z * w882505 z = 1 ∧ w763186 z * w731638 z * w882505 z = w316332 z / w137746 z ∧
    9 / 10 * ‖w099071.w221971 (z / 6)‖ ≤ ‖w763186 z‖ ∧ ‖w763186 z‖ ≤ 11 / 10 * ‖w099071.w221971 (z / 6)‖ ∧
    4 / 5 * ‖w099071.w221971 (z / 6)‖ ^ 2 ≤ ‖w882505 z‖ ∧ ‖w882505 z‖ ≤ 13 / 10 * ‖w099071.w221971 (z / 6)‖ ^ 2 ∧
    ‖w188036 z - 1‖ ≤ 120 * ‖w099071.w221971 (z / 6)‖ ^ 6 ∧ ‖w316332 z / w137746 z - 1‖ ≤ 3800 * ‖w099071.w221971 (z / 6)‖ ^ 6 ∧
    ‖w763186 z * (v153280 z - w731638 z * w882505 z)‖ ≤ 4000 * ‖w099071.w221971 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := w596958 h0 h
  have q := w982251 h
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  have w465394 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : w763186 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have w828684 : 0 ≤ E ^ 6 := by positivity
  have ql := w496622 a2
  have w626589 := w372190 a2
  have w686523 : 99 / 100 ≤ ‖w137746 z‖ := by linarith
  have w061666 : ‖w137746 z‖ ≤ 101 / 100 := by linarith
  have w010739 : 0 < ‖w137746 z‖ := by linarith
  have q0 : w137746 z ≠ 0 := norm_pos_iff.1 w010739
  have w586492 : v113116 z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : v113116 z * w882505 z = 1 := mul_inv_cancel₀ w586492
  have w277309 : w882505 z = w763186 z ^ 2 / w137746 z := by simp only [w882505, v113116, inv_div]
  have hsg : w763186 z * w731638 z * w882505 z = w316332 z / w137746 z := by
    rw [w277309]
    simp only [w731638]
    field_simp
  have nz : ‖w882505 z‖ = ‖w763186 z‖ ^ 2 / ‖w137746 z‖ := by rw [w277309, norm_div, norm_pow]
  have d : ‖w316332 z / w137746 z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : w316332 z / w137746 z - 1 = ((w316332 z - 1) - (w137746 z - 1)) / w137746 z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ w010739]
    have := norm_sub_le (w316332 z - 1) (w137746 z - 1)
    have := mul_le_mul_of_nonneg_left w686523 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : w763186 z * (v153280 z - w731638 z * w882505 z) = w188036 z - w316332 z / w137746 z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [v153280]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have w796779 := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 w796779
  norm_num at sl2 w796779
  refine ⟨s0, q0, w586492, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ w010739]
    have := mul_le_mul_of_nonneg_left w061666 (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ w010739]
    have := mul_le_mul_of_nonneg_left w686523 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (w188036 z - 1) (w316332 z / w137746 z - 1)
    rw [show w188036 z - 1 - (w316332 z / w137746 z - 1) = w188036 z - w316332 z / w137746 z by ring] at this
    linarith

end w710860

end

end w160848.K
