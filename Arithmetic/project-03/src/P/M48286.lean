module
public import P.M04317

@[expose] public section

noncomputable section



namespace w439130.w250134

private theorem w140529 : (1 / 4 : ℝ) ≤ Int.fract (liouvilleNumber 2) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have hL := LiouvilleNumber.partialSum_add_remainder hm 2
  have hpos := LiouvilleNumber.remainder_pos hm 2
  have hlt := LiouvilleNumber.remainder_lt 2 (m := (2 : ℝ)) le_rfl
  have hS : LiouvilleNumber.partialSum 2 2 = 5 / 4 := by
    simp [LiouvilleNumber.partialSum, Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hS] at hL
  norm_num [Nat.factorial] at hlt
  have hfl : ⌊liouvilleNumber 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [Int.fract, hfl]
  push_cast
  linarith

theorem w994294 {D j k : ℕ} (hj : j ≤ D) (hk : k ≤ D) (hjk : j ≠ k) :
    ‖(v272779 j - v272779 k)⁻¹‖ ≤ 4 * ((D : ℝ) + 1) ^ 2 := by
  set τ := Int.fract (liouvilleNumber 2) with hτ
  have w682388 : (1 / 4 : ℝ) ≤ τ := w140529
  have w551961 : (0 : ℝ) < τ := by linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have w578897 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : v272779 j - v272779 k = ((τ * ((k : ℝ) - j) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [v272779, ← hτ, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hkj : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    have : (k : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs this
    exact_mod_cast h1
  have w185804 : (j : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have w352744 : (k : ℝ) + 1 ≤ (D : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  rw [hsub, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos w551961,
    abs_of_pos (mul_pos hj1 w578897), inv_div]
  have hden : (0 : ℝ) < τ * |(k : ℝ) - j| := mul_pos w551961 (by linarith)
  rw [div_le_iff₀ hden]
  calc ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
        mul_le_mul w185804 w352744 w578897.le (by positivity)
    _ = 4 * ((D : ℝ) + 1) ^ 2 * (1 / 4) * 1 := by ring
    _ ≤ 4 * ((D : ℝ) + 1) ^ 2 * (τ * |(k : ℝ) - j|) := by
        rw [mul_assoc (4 * ((D : ℝ) + 1) ^ 2)]
        gcongr

end w439130.w250134
