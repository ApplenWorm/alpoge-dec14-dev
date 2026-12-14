import Mathlib
import P.M07405

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w715150 (z : ℂ) (a : ℝ) :
    v113116 z * Complex.exp (w520537 * a / 3) = w353116 z * Complex.exp (w520537 * (a - z) / 3) := by
  have x1 : w099071.w221971 (z / 6) ^ 2 = Complex.exp (w520537 * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (w520537 * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [w520537]
    push_cast
    ring
  simp only [w353116]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem w712832 (z : ℂ) (a : ℝ) : (w520537 * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (w520537 * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [w520537]
  constructor <;> simp

theorem w795422 (h0 : w847787) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(v113116 z * Complex.exp (w520537 * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖v113116 z * Complex.exp (w520537 * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := w493808 h0 h
  obtain ⟨w247127, w187560⟩ := w712832 z a
  rw [w715150]
  set w := Complex.exp (w520537 * ((a : ℂ) - z) / 3) with hw
  have w851052 : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, w247127]
  have w641249 : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, w247127, w187560]
  have e : w353116 z * w = w + (w353116 z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, w641249, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, w851052]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, w851052]
    have := w372190 p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem w788879 (h0 : w847787) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (v113116 z * Complex.exp (w520537 * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := w795422 h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have w042049 := Real.pi_gt_three
  have w182631 := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have w456038 : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have w475049 : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have w303567 : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 w456038).1 (abs_le.1 w456038).2
      linarith
    have w824431 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [w475049]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have w669257 : 0 < R := Real.exp_pos _
  have w588463 : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have w560602 := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have w475049 := (abs_le.1 k).1
  have w303567 := mul_le_mul_of_nonneg_left c w669257.le
  have w734877 := Real.exp_pos (8 * Real.pi)
  linarith

theorem w170689 (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem v651521 (h0 : w847787) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (v113116 z * Complex.exp (w520537 * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, w292208⟩ := w795422 h0 a hy
  have w734877 := Real.exp_pos (8 * Real.pi)
  have w669257 := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have w087246 : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [w170689 _ w087246] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have w087246 : z.im = 12 := by linarith
    have w475049 := (Complex.re_le_norm _).trans w292208
    rw [w087246, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at w475049
    linarith

theorem w596741 (h0 : w847787) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (v113116 z).re * (v113116 z).re + (v113116 z).im * (v113116 z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, w020316, -⟩ := v115716 h0 h
  obtain ⟨w465394, w056248, w393202, -⟩ := w785338 h0 h
  have e : (v113116 z).re * (v113116 z).re + (v113116 z).im * (v113116 z).im = ‖v113116 z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖v113116 z‖ * ‖w882505 z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖w099071.w221971 (z / 6)‖
  have w209388 : z.im * ‖w882505 z‖ ≤ 1 := by
    have w456038 := mul_le_mul_of_nonneg_left w020316 (show (0 : ℝ) ≤ z.im by linarith)
    have w475049 : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have w303567 := mul_le_mul w393202 w056248 w465394.le (by norm_num)
    nlinarith
  have w574720 : ‖w882505 z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (w882505 z)]
  have g1 : 1 ≤ ‖v113116 z‖ := by nlinarith [norm_nonneg (v113116 z), norm_nonneg (w882505 z)]
  have w223984 : z.im ≤ ‖v113116 z‖ := by nlinarith [norm_nonneg (v113116 z), norm_nonneg (w882505 z)]
  nlinarith

end w710860

end

end w160848.K
