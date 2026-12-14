module

public import Mathlib

@[expose] public section

namespace w357961.w003241
variable {q t μ : ℝ}
theorem v509008 (hq : 1 < q) (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ μ * q ^ ⌈Real.logb q (t / μ)⌉ ∧ μ * q ^ ⌈Real.logb q (t / μ)⌉ < q * t := by
  have e : q ^ Real.logb q (t / μ) = t / μ := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb q (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb q (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  constructor <;> linarith
theorem w622588 (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (h : m < n) : q * (μ * q ^ m) ≤ μ * q ^ n := by
  have h₁ : q ^ (m + 1) ≤ q ^ n := zpow_le_zpow_right₀ hq.le h
  rw [zpow_add_one₀ (by linarith)] at h₁
  nlinarith
theorem v633342 (hq : 1 < q) (hμ : 0 < μ) {m n : ℤ} (hm : t ≤ μ * q ^ m ∧ μ * q ^ m < q * t)
    (hn : t ≤ μ * q ^ n ∧ μ * q ^ n < q * t) : m = n := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · nlinarith [w622588 hq hμ h, hm.1, hn.2]
  · nlinarith [w622588 hq hμ h, hn.1, hm.2]

end w357961.w003241
