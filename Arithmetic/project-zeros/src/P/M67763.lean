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

theorem w029274 (x y : X) :
    w225675 (mid x y) ^ 2 = (w225675 x ^ 2 + w225675 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [w275544, w889675, mul_pow, w909958, v758105]; push_cast; ring

theorem w867172 {z x y : X} (e : w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have w621878 : dist z (w281695 x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := w322150 z x y
    rw [e] at h1
    have h2 := w029274 x y
    simp only [w530770] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := w715077 (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ w621878
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (w281695 z x (1 / 2)) (w281695 z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [w903466.v039638, w039291 x z, w039291 y z, hm']; push_cast; ring

end w903466

end w357961
