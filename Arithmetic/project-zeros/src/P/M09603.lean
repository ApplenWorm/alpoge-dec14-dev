module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace w883580.v820467

theorem w351870 {d m₀ : ℕ} (hd : 0 < d) (hm : 0 < m₀) {C ζ Y₀ : ℝ} (hC : 0 ≤ C)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hY : 0 < Y₀) :
    (((2 * ⌈C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2)⌉₊ + 1) ^ d *
      (⌊2 / ζ⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * (8 * C / m₀ + 3) ^ d / ζ ^ (d + 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have w944736 : (0 : ℝ) < m₀ := by exact_mod_cast hm
  set t : ℝ := Y₀ ^ ((1 : ℝ) / d) with w467053
  have ht : 0 < t := Real.rpow_pos_of_pos hY _
  have hmul : (2 * Y₀) ^ ((1 : ℝ) / d) = (2 : ℝ) ^ ((1 : ℝ) / d) * t :=
    Real.mul_rpow (by norm_num) hY.le
  have w354342 : (1 : ℝ) / d ≤ 1 := by
    rw [div_le_one hdR]; exact_mod_cast hd
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / d) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) w354342
      _ = 2 := Real.rpow_one 2
  have w398139 : 0 < (2 : ℝ) ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos (by norm_num) _
  set x : ℝ := C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * t / 2) with w366543
  have hxe : x = 2 * (2 : ℝ) ^ ((1 : ℝ) / d) * C / (m₀ * ζ) := by
    rw [w366543, hmul, div_eq_div_iff (by positivity) (by positivity)]; ring
  have hx0 : 0 ≤ x := by rw [hxe]; positivity
  have w501123 : x ≤ 4 * C / (m₀ * ζ) := by
    rw [hxe, div_le_div_iff_of_pos_right (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 hC
    linarith
  have hN : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have hF : ((⌊2 / ζ⌋₊ : ℕ) : ℝ) ≤ 2 / ζ := Nat.floor_le (by positivity)
  have hinv : (1 : ℝ) ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hA : 2 * ((⌈x⌉₊ : ℕ) : ℝ) + 1 ≤ (8 * C / m₀ + 3) / ζ := by
    have e1 : (8 * C / m₀ + 3) / ζ = 2 * (4 * C / (m₀ * ζ)) + 3 * (1 / ζ) := by ring
    rw [e1]; linarith
  have hB : ((⌊2 / ζ⌋₊ : ℕ) : ℝ) + 1 ≤ 3 / ζ := by
    have e2 : 3 / ζ = 2 / ζ + 1 / ζ := by ring
    rw [e2]; linarith
  have ha : 0 < 8 * C / m₀ + 3 := by positivity
  push_cast
  calc (2 * (⌈x⌉₊ : ℝ) + 1) ^ d * ((⌊2 / ζ⌋₊ : ℝ) + 1)
        ≤ ((8 * C / m₀ + 3) / ζ) ^ d * (3 / ζ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hA d) hB (by positivity) (by positivity)
    _ = 3 * (8 * C / m₀ + 3) ^ d / ζ ^ (d + 1) := by
          rw [div_pow, pow_succ, div_mul_div_comm, mul_comm ((8 * C / m₀ + 3) ^ d) 3]

end w883580.v820467
