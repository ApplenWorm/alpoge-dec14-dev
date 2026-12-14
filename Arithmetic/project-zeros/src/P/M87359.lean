module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace w920300.w274936

theorem w541538 {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (w815056 : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx w815056

theorem v524025 {S D w234265 G h x I a₀ μ w268332 w065508 c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ w234265)
    (hx : (99 + 18 * w234265) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (w046396 : w268332 + w065508 ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ w268332)
    (hq : w234265 * (G - c₂) - c₄ ≤ w065508) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - w234265 * G + I * a₀ / (3 * Real.sqrt x) := by
  have w832365 : 0 < 99 + 18 * w234265 := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * w234265 ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq w832365.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have w060340 : h ≤ I * h := by nlinarith
  have w556402 : 0 ≤ I * h := by positivity
  have w423175 : w234265 * c₂ ≤ w234265 * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * w234265) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs w556402]
  rw [he]
  linarith

end w920300.w274936
