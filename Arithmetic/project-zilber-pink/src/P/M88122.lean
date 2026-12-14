module

public import P.M71103

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466 v767560
variable {L : Type*} [w694147 L] (hm : v296260 L = 1)
include hm

theorem w432460 (x : w560912 L) : x.w219048.v463997 = 0 := by
  rw [w560912.w219048, w669734, hm]; ring

theorem w859308 (x : w560912 L) (c : ℝ) : (x.v933416 c).w219048 = x.w219048 := by
  simp only [w560912.w219048, w028171, w669734, hm]
  congr 1; ring

theorem w549154 (x : w560912 L) : x.w219048.w219048 = x.w219048 := by
  show x.w219048.v933416 (-x.w219048.v463997) = x.w219048
  rw [w432460 hm, neg_zero, w352774]

theorem w988900 (c : ℝ) : (const c : w560912 L).w219048 = 0 := by
  rw [w560912.w219048, w727818, hm, ← w787464, w028171,
    show c + -(c * 1) = 0 by ring, w352774]

theorem w401340 (x y : w560912 L) : w530770 x.w219048 y.w219048 = w530770 x y - x.v463997 * y.v463997 := by
  simp only [w560912.w219048, w129695, w744319, w669734, hm]
  ring

theorem w643623 (x : w560912 L) : w225675 x.w219048 ^ 2 = w225675 x ^ 2 - x.v463997 ^ 2 := by
  rw [← w206583, ← w206583, w401340 hm]; ring

theorem w633724 (x y : w560912 L) :
    dist x y ^ 2 = dist x.w219048 y.w219048 ^ 2 + (x.v463997 - y.v463997) ^ 2 := by
  rw [v758105, v758105, w643623 hm, w643623 hm, w401340 hm]; ring

theorem w473092 (x y : w560912 L) : dist x.w219048 y.w219048 ≤ dist x y := by
  have := w633724 hm x y
  nlinarith [dist_nonneg (x := x.w219048) (y := y.w219048), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.v463997 - y.v463997)]

theorem w026391 (x : w560912 L) (c : ℝ) : w225675 x.w219048 ≤ dist x (const c) := by
  have h := w473092 hm x (const c)
  rw [w988900 hm] at h
  exact h

theorem w257955 (x : w560912 L) : w225675 x.w219048 ≤ w225675 x := by
  have h := w026391 hm x 0
  rw [← w787464, w352774] at h
  exact h

theorem w663079 (x : w560912 L) (c : ℝ) :
    dist x (const c) ^ 2 = w225675 x.w219048 ^ 2 + (x.v463997 - c) ^ 2 := by
  rw [w633724 hm, w988900 hm, w727818, hm, mul_one]
  rfl

theorem w695728 (x y : w560912 L) :
    w225675 (mid x y).w219048 ^ 2 ≤ (w225675 x.w219048 ^ 2 + w225675 y.w219048 ^ 2) / 2 - dist x.w219048 y.w219048 ^ 2 / 4 := by
  have h := w283495 x y (const ((x.v463997 + y.v463997) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), w663079 hm, w663079 hm,
    w663079 hm, w633724 hm x y] at h
  nlinarith [sq_nonneg ((mid x y).v463997 - (x.v463997 + y.v463997) / 2)]

end w560912
end w357961
