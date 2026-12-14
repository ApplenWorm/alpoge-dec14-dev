module

public import P.M19375

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961

namespace w903466
variable {X Y : Type*} [MetricSpace X] [w903466 X] [v767560 X] [MetricSpace Y] [w903466 Y] [v767560 Y]
open v767560

theorem w322150 (z x y : X) : w530770 z (mid x y) = w530770 z (x ⊞₂ y) / 2 := by
  rw [w275544, w659468]; push_cast; ring

theorem w029274 (x y : X) : w225675 (mid x y) ^ 2 = (w225675 x ^ 2 + w225675 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [w275544, w889675, mul_pow, w909958, v758105]; push_cast; ring

theorem w867172 {z x y : X} (e : w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have w755921 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (w281695 x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, v758105 z, w322150, w029274, e, v758105 z x, v758105 z y]; ring
  have flat := w715077 (by norm_num) cn w755921 w755921
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [w661912 x, w661912 y, box, box, v039638, mul_pow, mid, mid, flat]
  push_cast; ring

end w903466

end w357961
