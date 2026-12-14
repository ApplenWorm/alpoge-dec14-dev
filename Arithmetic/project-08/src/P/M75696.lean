import P.M54950

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w903466

namespace w753329

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w372533 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * w225675 x ^ 2 - w225675 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [v758105, w889675, w126598, hc, w530770]
  ring

theorem w768133 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ w225675 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ w225675 x - w225675 y / 2 + e ^ 2 / c := by
  have h4 := w372533 x y
  have hr : w225675 y ≤ w225675 x + dist y x := by
    have := dist_triangle y x 0
    unfold w225675
    linarith
  have w579870 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have w190203 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * w225675 x - w225675 y := by linarith
  have w223204 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ w579870 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (w225675 x - w225675 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * w225675 x - w225675 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA w190203]
    nlinarith [sq_nonneg (w225675 x - w225675 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end w753329

theorem w775235 : w753329 := fun x y e c hd hc hx => by
  have := w753329.w768133 x y e c hd hc hx
  linarith

end w439130.E.w969710
