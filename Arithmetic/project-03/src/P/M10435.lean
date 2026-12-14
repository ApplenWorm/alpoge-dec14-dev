module
public import P.M04309

@[expose] public section

namespace w439130.v447140

theorem w359382 : w993199 := by
  intro d K e t₀ k κ β η s L M w573261 G w430520 hs w165403 w333829 w887682 hL w742135 hM ht₀ w651975 hlu hG hκ
  have w021406 : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast w430520
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have w404670 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have w049967 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have w491383 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left w887682 hK0, mul_nonneg he0 hs0]
  have w328243 : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg w404670 (mul_nonneg hs0 w579870), sub_nonneg.2 hM, mul_nonneg w404670 (sub_nonneg.2 w333829)]
  have w088676 : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * w049967
  have w983444 : (K : ℝ) * ((1 - η) * L) ≤ K * w573261 := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG w404670
  have key : (K : ℝ) * w573261 + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * w573261 - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL w328243]

end w439130.v447140
