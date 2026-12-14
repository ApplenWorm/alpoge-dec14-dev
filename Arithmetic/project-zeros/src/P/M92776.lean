module
public import Mathlib

@[expose] public section

namespace w883580

theorem w249988 (D : ℝ) (c : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, (D * Real.log m) ^ c ≤ m := by
  have h := Real.isLittleO_pow_log_id_atTop (n := c)
  have hε : (0 : ℝ) < 1 / (|D| ^ c + 1) := by positivity
  have h1 := h.def hε
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (D * Real.log x) ^ c ≤ x := by
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 ≤ x := by linarith
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    have hD : 0 ≤ |D| ^ c := by positivity
    have hr : |D| ^ c / (|D| ^ c + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc (D * Real.log x) ^ c ≤ |(D * Real.log x) ^ c| := le_abs_self _
      _ = |D| ^ c * |Real.log x ^ c| := by rw [mul_pow, abs_mul, abs_pow]
      _ ≤ |D| ^ c * (1 / (|D| ^ c + 1) * x) := mul_le_mul_of_nonneg_left hx hD
      _ = |D| ^ c / (|D| ^ c + 1) * x := by ring
      _ ≤ x := by nlinarith
  exact tendsto_natCast_atTop_atTop.eventually h2

end w883580
