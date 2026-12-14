module
public import P.M04309

@[expose] public section

namespace w439130.v447140

theorem w689142 : w469493 := by
  intro d κ _hd hk
  obtain ⟨h2, hineq⟩ := hk
  have hκ : 0 < κ := by linarith
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w462571 : κ ^ (2 * 2) = κ ^ 4 := by norm_num
  rw [w462571] at hineq
  have h1 : 4 * κ ^ 2 ≤ (4 * (κ - 1)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 3 * κ - 2)]
  have hA : (d : ℝ) * (4 * κ ^ 2) ≤ κ ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left h1 w579870) hineq
  have hB : κ ^ 2 * (4 * d) ≤ κ ^ 2 * κ ^ 2 := by linarith
  have hC : 4 * (d : ℝ) ≤ κ ^ 2 := le_of_mul_le_mul_left hB (by positivity)
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = κ := Real.sqrt_sq hκ.le

end w439130.v447140
