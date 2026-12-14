import P.M45289
import P.M08631
set_option autoImplicit false

namespace w675311.E
open NumberField Module w341306 w341306.w618655 w812874

theorem v998734.v952775 {r : ℕ} {d : ℝ} (r1 : 1 ≤ r) (d1 : 1 ≤ d) : (4 * d) ^ r ≤ w236842 2 r d ∧ 4 * d ≤ w236842 2 r d ∧ r * (4 * 2 ^ r * d) ^ r ≤ w236842 2 r d := by
  have w838305 : 2 ≤ 2 * d := by linarith
  have x1 := one_le_two.trans w838305
  have a : 4 * d ≤ (2 * d) ^ 2 := by nlinarith
  have b : 2 ^ r ≤ (2 * d) ^ r := pow_le_pow_left₀ zero_le_two w838305 r
  have c : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have e : 4 * 2 ^ r * d ≤ (2 * d) ^ (2 + r) := by
    rw [pow_add, mul_right_comm]
    exact mul_le_mul a b (by positivity) (by positivity)
  refine ⟨(pow_le_pow_left₀ (by positivity) a r).trans ?_, a.trans (pow_le_pow_right₀ x1 (by nlinarith)),
    (mul_le_mul (c.trans b) (pow_le_pow_left₀ (by positivity) e r) (by positivity) (by positivity)).trans ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ x1 (by nlinarith)
  · rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x1 (by nlinarith)

theorem w710261 : v119115 → w990209 → w424664 := by
  refine fun _ _ => ⟨2, fun K _ _ D w109557 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := v998734.v952775 (finrank_pos (R := ℚ) (M := K)) (v560712 K)
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I w109557 hI
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)))⟩, g⟩
  · obtain ⟨z, h⟩ := v163401 K w109557 y
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D))⟩

end w675311.E
