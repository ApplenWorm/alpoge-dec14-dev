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

theorem w432460 (x : w560912 L) : x.w219048.v463997 = 0 := by rw [w219048, w669734, hm]; ring

theorem w859308 (x : w560912 L) (c : ℝ) : (x.v933416 c).w219048 = x.w219048 := by
  rw [w219048, w219048, w028171, w669734, hm]; congr 1; ring

theorem w549154 (x : w560912 L) : x.w219048.w219048 = x.w219048 := w859308 hm x _

theorem w988900 (c : ℝ) : (const c : w560912 L).w219048 = 0 := by
  rw [← w787464, w859308 hm, w219048, w745794, neg_zero, w352774]

theorem w401340 (x y : w560912 L) : w530770 x.w219048 y.w219048 = w530770 x y - x.v463997 * y.v463997 := by
  rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, w744319, w432460 hm, w219048, w129695]; ring

theorem w643623 (x : w560912 L) : w225675 x.w219048 ^ 2 = w225675 x ^ 2 - x.v463997 ^ 2 := by
  rw [← w206583, ← w206583, w401340 hm, sq]

theorem w633724 (x y : w560912 L) : dist x y ^ 2 = dist x.w219048 y.w219048 ^ 2 + (x.v463997 - y.v463997) ^ 2 := by
  rw [v758105, v758105, w643623 hm, w643623 hm, w401340 hm]; ring

theorem w473092 (x y : w560912 L) : dist x.w219048 y.w219048 ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [w633724 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem w026391 (x : w560912 L) (c : ℝ) : w225675 x.w219048 ≤ dist x (const c) := by
  have := w473092 hm x (const c)
  rwa [w988900 hm] at this

theorem w257955 (x : w560912 L) : w225675 x.w219048 ≤ w225675 x := w026391 hm x 0

theorem w663079 (x : w560912 L) (c : ℝ) : dist x (const c) ^ 2 = w225675 x.w219048 ^ 2 + (x.v463997 - c) ^ 2 := by
  rw [w633724 hm, w988900 hm, w727818, hm, mul_one, w225675]

theorem w695728 (x y : w560912 L) :
    w225675 (mid x y).w219048 ^ 2 ≤ (w225675 x.w219048 ^ 2 + w225675 y.w219048 ^ 2) / 2 - dist x.w219048 y.w219048 ^ 2 / 4 := by
  have cn := w773463 x y (const ((x.v463997 + y.v463997) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, w663079 hm, w663079 hm, w663079 hm,
    w633724 hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((w281695 x y (1 / 2)).v463997 - (x.v463997 + y.v463997) / 2)]

end w560912
end w357961
