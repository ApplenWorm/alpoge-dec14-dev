module
public import P.M61903

@[expose] public section

namespace w387988

private lemma w279693 (A B : ℤ) :
    |(w160820 A B : ℝ)| ≤ (max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6 := by
  set M := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have h1 : (|A| : ℝ) ^ 3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 : ℝ) ≤ M := le_max_right _ _
  have hD : |(w160820 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
    unfold w160820
    push_cast
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * |(A : ℝ)| ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num
  have h32 : (32 : ℝ) ≤ M ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
  calc |(w160820 A B : ℝ)| ≤ 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := hD
    _ ≤ 32 * M := by linarith
    _ ≤ M ^ 5 * M := by nlinarith
    _ = M ^ 6 := by ring

private lemma w949179 (A B : ℤ) (hD : w160820 A B ≠ 0) :
    Real.log |(w160820 A B : ℝ)| ≤ 6 * w444119 A B := by
  have hpos : 0 < |(w160820 A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  calc Real.log |(w160820 A B : ℝ)|
      ≤ Real.log ((max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2) ^ 6) :=
        Real.log_le_log hpos (w279693 A B)
    _ = 6 * w444119 A B := by
        rw [Real.log_pow, w444119]
        norm_num

theorem w274919 : w785851 := by
  rintro c ⟨hc, h⟩
  refine ⟨by positivity, fun A B hD hR P hP => ?_⟩
  calc c / 6 * Real.log |(w160820 A B : ℝ)| ≤ c / 6 * (6 * w444119 A B) :=
        mul_le_mul_of_nonneg_left (w949179 A B hD) (by positivity)
    _ = c * w444119 A B := by ring
    _ ≤ w633609 P := h A B hD hR P hP

end w387988

end
