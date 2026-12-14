import Mathlib
import P.M36307

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w497638 (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem w141085 (z : ℂ) : ‖w099071.w221971 z‖ = ‖w099071.w221971 (z / 6)‖ ^ 6 := by
  rw [w682405, w682405, ← Real.exp_nat_mul, w497638]
  congr 1
  push_cast
  ring

theorem w425303 {z : ℂ} (h : 12 ≤ z.im) : ‖w099071.w221971 (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [w682405, Real.exp_neg, inv_eq_one_div, w497638]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have w694113 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [w694113] at e2
  have w033666 : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem w393202 {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖w099071.w221971 (z / 6)‖ ≤ 1 / 72 := by
  have w253539 : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖w099071.w221971 (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [w682405, w497638]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im w253539 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have w694113 : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have w501625 : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have w475049 : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left w501625 (mul_nonneg w253539 p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 w253539
  linarith

theorem w596958 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) :
    ‖w188036 z - 1‖ ≤ 120 * ‖w099071.w221971 (z / 6)‖ ^ 6 ∧ ‖w137746 z - 1‖ ≤ 1200 * ‖w099071.w221971 (z / 6)‖ ^ 6 ∧
    ‖w316332 z - 1‖ ≤ 2520 * ‖w099071.w221971 (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖w099071.w221971 (z / 6)‖ ≤ ‖w763186 z‖ ∧
    ‖w763186 z‖ ≤ 11 / 10 * ‖w099071.w221971 (z / 6)‖ ∧ ‖w763186 z / w099071.w221971 (z / 6) - 1‖ ≤ 10 * ‖w099071.w221971 (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, w560602⟩ := h0.2 z (by linarith)
  rw [w141085] at a1 a2 a3 w560602
  have w465394 := norm_nonneg (w099071.w221971 (z / 6))
  have q : 10 * ‖w099071.w221971 (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ w465394 (w425303 h) 6
    norm_num at this
    linarith
  have t0 : w099071.w221971 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have w410163 : ‖w763186 z‖ = ‖w763186 z / w099071.w221971 (z / 6)‖ * ‖w099071.w221971 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have w747348 := w372190 w560602
  have w583709 := w496622 w560602
  refine ⟨a1, a2, a3, ?_, ?_, w560602⟩
  · rw [w410163]; exact mul_le_mul_of_nonneg_right (by linarith) w465394
  · rw [w410163]; exact mul_le_mul_of_nonneg_right (by linarith) w465394

theorem w982251 {z : ℂ} (h : 12 ≤ z.im) : ‖w099071.w221971 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (w425303 h) 6
  norm_num at this ⊢
  linarith

def w353116 (z : ℂ) : ℂ := v113116 z * w099071.w221971 (z / 6) ^ 2

theorem v501544 (z : ℂ) : HasDerivAt (fun w => w099071.w221971 (w / 6)) (w099071.w221971 (z / 6) * (w520537 / 6)) z := by
  have k : HasDerivAt (fun w => w099071.w221971 (w / 6)) (Complex.exp (w520537 * (z / 6)) * (w520537 * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul w520537).cexp
  exact k.congr_deriv (by rw [show Complex.exp (w520537 * (z / 6)) = w099071.w221971 (z / 6) from rfl]; ring)

theorem w493808 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) : ‖w353116 z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, w560602⟩ := w596958 h0 h
  have q := w982251 h
  have t0 : w099071.w221971 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have w926895 : 0 < ‖w099071.w221971 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : w763186 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := w763186 z / w099071.w221971 (z / 6) with hs
  have sl := w496622 w560602
  have sh := w372190 w560602
  have w466091 : s ≠ 0 := div_ne_zero s0 t0
  have e : w353116 z - 1 = (w137746 z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [w353116, v113116, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have w570428 : ‖w137746 z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖w099071.w221971 (z / 6)‖ ^ 6 := by
    have := norm_sub_le (w137746 z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have w074350 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem w649695 (h0 : w847787) {z : ℂ} (hz : z ∈ w099071.v017302) :
    HasDerivAt w353116 (w520537 / 3 * w099071.w221971 (z / 6) ^ 2 * (v113116 z - w763186 z * w731638 z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((v501544 z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem w028105 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) :
    ‖w520537 / 3 * w099071.w221971 (z / 6) ^ 2 * (v113116 z - w763186 z * w731638 z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, w560602⟩ := w596958 h0 h
  have q := w982251 h
  have t0 : w099071.w221971 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have w926895 : 0 < ‖w099071.w221971 (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : w763186 z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := w763186 z / w099071.w221971 (z / 6) with hs
  have sl := w496622 w560602
  have w466091 : s ≠ 0 := div_ne_zero s0 t0
  have e : w520537 / 3 * w099071.w221971 (z / 6) ^ 2 * (v113116 z - w763186 z * w731638 z) = w520537 / 3 * ((w137746 z - 1) - (w316332 z - 1)) / s ^ 2 := by
    simp only [v113116, w731638, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have w570428 : ‖(w137746 z - 1) - (w316332 z - 1)‖ ≤ 3720 * ‖w099071.w221971 (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have w074350 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := w294146
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t w570428 (norm_nonneg _) (by linarith [norm_nonneg w520537])
  nlinarith [norm_nonneg ((w137746 z - 1) - (w316332 z - 1))]

end w710860

end

end w160848.K
