module
public import P.M38376

@[expose] public section

noncomputable section
namespace w883580
namespace w613055

theorem w440569 (A α : ℕ) (x : ℝ) : v117186 A α x ≤ 1 := min_le_left _ _

theorem w453870 (A α : ℕ) : v117186 A α 0 = 0 := by
  unfold v117186
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem w684448 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => v117186 A α (φ μ) := by
  unfold v117186
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end w613055
end w883580
