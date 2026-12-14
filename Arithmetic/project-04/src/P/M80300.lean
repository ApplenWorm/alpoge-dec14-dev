module
public import P.M81398

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem w052202 {K : Type*} [Field K] (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {g₂ g₃ : K} (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) (hD : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    1 ≤ v ((12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728)) ∨
      1 ≤ v (216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728)) := by
  have h2' : (2 : K) ≠ 0 := fun h => by simp [h] at h2
  have w977972 : (3 : K) ≠ 0 := fun h => by simp [h] at h3
  have h1728 : (1728 : K) ≠ 0 := by
    have e : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ h2') (pow_ne_zero _ w977972)
  have hden : ((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728 = g₂ ^ 3 - 27 * g₃ ^ 2 := by
    rw [div_eq_iff h1728]
    ring
  have w855235 : v 12 = 1 := by
    have e : (12 : K) = 2 ^ 2 * 3 := by norm_num
    rw [e, map_mul, map_pow, h2, h3]
    norm_num
  have w846993 : v 216 = 1 := by
    have e : (216 : K) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [e, map_mul, map_pow, map_pow, h2, h3]
    norm_num
  have w356398 : v 27 = 1 := by
    have e : (27 : K) = 3 ^ 3 := by norm_num
    rw [e, map_pow, h3]
    norm_num
  have w889214 : 0 < v (g₂ ^ 3 - 27 * g₃ ^ 2) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hD)
  rw [hden, map_div₀, map_div₀, map_mul, map_pow, map_mul, w855235, w846993, one_mul, one_mul,
    le_div_iff₀ w889214, le_div_iff₀ w889214]
  simp only [one_mul]
  rw [or_iff_not_imp_left, not_le]
  intro ha
  by_contra hb
  rw [not_le] at hb
  have hle := Valuation.map_sub v (g₂ ^ 3) (27 * g₃ ^ 2)
  rw [map_mul, w356398, one_mul, map_pow, map_pow] at hle
  have e1 : v g₂ ^ 3 < v (g₂ ^ 3 - 27 * g₃ ^ 2) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hg₂ (show 2 ≤ 3 by norm_num)) ha
  have e2 : v g₃ ^ 2 < v (g₂ ^ 3 - 27 * g₃ ^ 2) :=
    lt_of_le_of_lt (pow_le_of_le_one zero_le hg₃ two_ne_zero) hb
  exact absurd hle (not_le.mpr (max_lt e1 e2))

end w387988.v622112
