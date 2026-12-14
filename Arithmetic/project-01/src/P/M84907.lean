import P.M99403
import P.M93441

set_option autoImplicit false
namespace w341306.w618655

theorem w325519 : w087046 → w899759 → w088940 := by
  refine fun _ _ => ⟨Nat.succ, Computable.succ, fun σ n hn K _ _ S g hg => ?_⟩
  obtain ⟨γ, b, w277002, w747348, hb⟩ := w805095.v569708 (w805095.w410811 K) S g hg
  refine ⟨γ, b, w277002, w747348.trans ?_, hb⟩
  have d1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  have r1 : 0 < Module.finrank ℚ K := Module.finrank_pos
  generalize |(NumberField.discr K : ℝ)| = D at d1 ⊢
  generalize Module.finrank ℚ K = r at r1 ⊢
  have h1 : (2 : ℝ) ^ r * D ≤ (2 * D) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ d1 r1.ne') (by positivity)
  have h2 : r * n ≤ (2 * r) ^ (σ + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (hn.trans (Nat.lt_pow_self (by omega)).le)
  have h0 : (0 : ℝ) ≤ 2 ^ r * D := mul_nonneg (by positivity) (zero_le_one.trans d1)
  refine (pow_le_pow_left₀ h0 h1 n).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) h2

end w341306.w618655
