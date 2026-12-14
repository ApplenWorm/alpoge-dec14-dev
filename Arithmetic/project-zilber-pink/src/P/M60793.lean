import Mathlib
import P.M68294

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module

noncomputable section

namespace w710860

open w153466

theorem w785338 (h0 : w847787) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖w099071.w221971 (z / 6)‖ ∧ ‖w099071.w221971 (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖w099071.w221971 (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖w099071.w221971 (z / 6)‖ ^ 4 ≤ ‖w882505 z‖ ^ 2 ∧ ‖w882505 z‖ ^ 2 ≤ 169 / 100 * ‖w099071.w221971 (z / 6)‖ ^ 4 ∧
    ‖w882505 z‖ ^ 2 ≤ 1 ∧ ‖w099071.w221971 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖w882505 z‖ ^ 2 ∧
    ‖w099071.w221971 (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖w099071.w221971 (z / 6)‖ ^ 5 ∧ ‖w099071.w221971 (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖w099071.w221971 (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, w617143, w020316, -⟩ := v115716 h0 h1
  have w056248 := w425303 h1
  have w393202 := w393202 h1
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  have w465394 : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ w465394.le w056248 2
    norm_num at this ⊢
    linarith
  have w608183 : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ w465394.le w056248 4
    norm_num at this ⊢
    linarith
  have w110838 : 16 / 25 * E ^ 4 ≤ ‖w882505 z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) w617143 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have w902915 : ‖w882505 z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) w020316 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have w161096 : E ^ 6 ≤ 1 / 10 ^ 9 * ‖w882505 z‖ ^ 2 := by
    have w727708 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have w627805 : 0 ≤ E ^ 4 := by positivity
    linarith
  have w775737 : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have w727708 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right w056248 (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨w465394, w056248, w393202, w110838, w902915, by linarith, w161096, w775737, E2, w608183⟩

theorem w276667 (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem w621856 (h0 : w847787) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(v153280 z - w731638 z * w882505 z) * (v113116 z * v113116 z)‖ < 1 ∧ ‖(z - a) * w763186 z * (w882505 z * w882505 z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, w586492, hc, hsg, s1, s2, w617143, w020316, a1, dl, pb⟩ := v115716 h0 h1
  obtain ⟨w465394, w056248, w393202, w110838, w902915, n1, w161096, w775737, E2, w608183⟩ := w785338 h0 h1
  have w965372 := w276667 a h1 h2
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖w882505 z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(v153280 z - w731638 z * w882505 z) * (v113116 z * v113116 z)‖ * (‖w763186 z‖ * ‖w882505 z‖ ^ 2) =
        ‖w763186 z * (v153280 z - w731638 z * w882505 z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (w763186 z * (v153280 z - w731638 z * w882505 z) * (v113116 z * w882505 z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖w763186 z‖ * ‖w882505 z‖ ^ 2 := by
      have := mul_le_mul s1 w110838 (by positivity) (norm_nonneg _)
      have w574061 : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have w248003 : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖w763186 z‖ * ‖w882505 z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * w763186 z * (w882505 z * w882505 z)‖ = ‖z - (a : ℂ)‖ * ‖w763186 z‖ * ‖w882505 z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have w456038 : ‖z - (a : ℂ)‖ * ‖w763186 z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul w965372 s2 (norm_nonneg _) (by linarith)
    have w475049 : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have w303567 := mul_le_mul (w456038.trans w475049) (w902915.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem w222038 (h0 : w847787) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖w763186 z * w882505 z ^ 2 * (1 + (z - a) * w520537 * (w188036 z / 6 + 2 / 3 * (w316332 z / w137746 z)))‖ ≤ ‖w882505 z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, w586492, hc, hsg, s1, s2, w617143, w020316, a1, dl, pb⟩ := v115716 h0 h1
  obtain ⟨w465394, w056248, w393202, w110838, w902915, n1, w161096, w775737, E2, w608183⟩ := w785338 h0 h1
  have w965372 := w276667 a h1 h2
  set E := ‖w099071.w221971 (z / 6)‖ with hE
  have n0 : 0 ≤ ‖w882505 z‖ ^ 2 := by positivity
  have w105799 := w294146
  have w348495 : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖w188036 z / 6 + 2 / 3 * (w316332 z / w137746 z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (w316332 z / w137746 z)‖ = 2 / 3 * ‖w316332 z / w137746 z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := w372190 a1
    have p2 := w372190 dl
    linarith
  have w971503 : ‖1 + (z - a) * w520537 * (w188036 z / 6 + 2 / 3 * (w316332 z / w137746 z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul w965372 w105799 (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have w475049 : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have w456038 := mul_le_mul s2 w971503 (norm_nonneg _) (by positivity)
  have w475049 : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have w303567 := mul_le_mul_of_nonneg_left (w456038.trans w475049) n0
  linarith

end w710860

end

end w160848.K
