import Mathlib
import P.M60793

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w265926 (h0 : w847787) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖w763186 z * (v153280 z - w731638 z * w882505 z) + (z - a) * w520537 * w763186 z ^ 2 *
      ((v153280 z - w731638 z * w882505 z) ^ 2 / 12 + 720 * w882505 z ^ 2)‖ ≤ ‖w882505 z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, w586492, hc, hsg, s1, s2, w617143, w020316, a1, dl, pb⟩ := v115716 h0 h1
  obtain ⟨w465394, w056248, w393202, w110838, w902915, n1, w161096, w775737, E2, w608183⟩ := w785338 h0 h1
  have w965372 := w276667 a h1 h2
  have e2 : w763186 z * (v153280 z - w731638 z * w882505 z) + (z - a) * w520537 * w763186 z ^ 2 *
      ((v153280 z - w731638 z * w882505 z) ^ 2 / 12 + 720 * w882505 z ^ 2) = w763186 z * (v153280 z - w731638 z * w882505 z) +
      (z - a) * w520537 * ((w763186 z * (v153280 z - w731638 z * w882505 z)) ^ 2 / 12 + 720 * (w763186 z * w882505 z) ^ 2) := by ring
  rw [e2]
  set P := w763186 z * (v153280 z - w731638 z * w882505 z) with hP
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  set n := ‖w882505 z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have w105799 := w294146
  have w248003 : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have w931234 : E ^ 10 ≤ E ^ 2 * n := by
    have w456038 := mul_le_mul_of_nonneg_left w608183 (by positivity : (0 : ℝ) ≤ E ^ 6)
    have w475049 := mul_le_mul_of_nonneg_left w110838 (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have w838305 : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have w402292 : ‖w763186 z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have w674330 : ‖P ^ 2 / 12 + 720 * (w763186 z * w882505 z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (w763186 z * w882505 z) ^ 2‖ = 720 * (‖w763186 z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have w175309 : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have w187560 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have w456038 := mul_le_mul_of_nonneg_right w056248 w465394.le
    have w475049 := mul_le_mul w393202 w056248 w465394.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul w965372 w105799 (norm_nonneg _) (by linarith)) w674330 (norm_nonneg _) (by positivity)
  have w353047 : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have w629055 : ‖P + (z - a) * w520537 * (P ^ 2 / 12 + 720 * (w763186 z * w882505 z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖w520537‖ * ‖P ^ 2 / 12 + 720 * (w763186 z * w882505 z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * w520537), norm_mul (z - (a : ℂ)) w520537]
  linarith

theorem w627871 (h0 : w847787) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(w520537 * w188036 z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖w099071.w221971 (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := v115716 h0 h1
  have e1 : w520537 * w188036 z / 6 * e = w520537 / 6 * e + w520537 * (w188036 z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(v859285 e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have w475049 : |(w520537 * (w188036 z - 1) / 6 * e).im| ≤ ‖w520537‖ * ‖w188036 z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have w303567 : ‖w520537‖ * ‖w188036 z - 1‖ ≤ 7 * (120 * ‖w099071.w221971 (z / 6)‖ ^ 6) :=
    mul_le_mul w294146 a1 (norm_nonneg _) (by norm_num)
  have w824431 := mul_le_mul_of_nonneg_right w303567 (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have w353047 := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem w931506 (h0 : w847787) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).im| +
        7 / 3 * (3800 * ‖w099071.w221971 (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).re| +
        7 / 3 * (3800 * ‖w099071.w221971 (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := v115716 h0 h1
  have hX : w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z =
      -(w520537 / 3) * e + -(w520537 / 3) * ((w316332 z / w137746 z - 1) * e) := by
    linear_combination (-(w520537 / 3) * e) * hsg
  rw [hX]
  set u := -(w520537 / 3) * ((w316332 z / w137746 z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖w099071.w221971 (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have w456038 := mul_le_mul w294146 dl (norm_nonneg _) (by norm_num)
    have w475049 := mul_le_mul_of_nonneg_right w456038 (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(w520537 / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (v859285 e).1]
      ring
    have w475049 : |-(2 * Real.pi / 3) * e.re| ≤ |(-(w520537 / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at w475049
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(w520537 / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (v859285 e).2.1]
      ring
    have w475049 : |2 * Real.pi / 3 * e.im| ≤ |(-(w520537 / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at w475049
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem v966035 (h0 : w847787) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(v153280 z - w731638 z * w882505 z) * (v113116 z * v113116 z)‖ < 1 ∧ ‖(z - a) * w763186 z * (w882505 z * w882505 z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(w520537 * w188036 z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * w763186 w * (w882505 w * w882505 w)) z‖ +
        ‖deriv (fun w => (w - a) * w763186 w * (v153280 w - w731638 w * w882505 w)) z‖) * ‖e‖ ≤
      2 * |(w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).im| +
        2 * ‖w882505 z‖ ^ 2 * |(w520537 * w763186 z * (-w731638 z / 3) * e * w882505 z).re| := by
  obtain ⟨c1, c2⟩ := w621856 h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, w586492, -⟩ := v115716 h0 h1
  obtain ⟨-, -, -, -, -, n1, w161096, -⟩ := w785338 h0 h1
  have hz : z ∈ w099071.v017302 := show 0 < z.im by linarith
  rw [(w110546 h0 (a : ℂ) hz w586492).deriv, (w469865 h0 (a : ℂ) hz w586492).deriv]
  have w747348 := w222038 h0 a h1 h2
  have w583709 := w265926 h0 a h1 h2
  have bL := w627871 h0 h1 e
  obtain ⟨w596062, w804753⟩ := w931506 h0 h1 e
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  set n := ‖w882505 z‖ ^ 2 with hn
  set w219224 := 7 / 3 * (3800 * E ^ 6) with w058584
  have w314287 : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have w176694 : 0 ≤ w219224 := by positivity
  have w183657 : n * w219224 ≤ w219224 := mul_le_of_le_one_left w176694 n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * w219224 + 2 * (n * w219224) ≤ 41 / 100 * n := by
    rw [w058584] at w183657 ⊢
    linarith
  have w133564 := mul_le_mul hc hAB w314287 (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add w747348 w583709) w314287
  have x1 := mul_le_mul_of_nonneg_left w804753 (by positivity : (0 : ℝ) ≤ 2 * n)
  have w160042 := abs_nonneg e.re
  linarith

end w710860

end

end w160848.K
