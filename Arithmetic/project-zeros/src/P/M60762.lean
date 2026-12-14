module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548.w872074

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w037728 (K : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ) (C : ℕ), w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    sc.T ≤ ϖ ∧ (K : ℝ) * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 := by
  refine ⟨729 * K + 2, fun c hc sc g hE ε Θ r κ m N ϖ i₀ kl w202795 C w712974 => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := w712974.w076532
  have w957186 : (2 : ℝ) ^ c ≤ sc.T := le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) c) w712974.w241964
  have w009678 : 2 ≤ c := by omega
  have w216720 : (4 : ℝ) ≤ sc.T := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) w009678
    norm_num at h
    linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  constructor
  · obtain ⟨-, -, -, hβ, -⟩ := hE.w654594
    have w944431 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) w009678
    have hsq : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
    have w354342 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
    have hb := mul_le_mul_of_nonneg_left w354342 g.w751549.le
    rw [w712974.w631386]
    linarith
  · unfold w648824.v670591
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ ((2 : ℝ) / 729) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_add w404670]
      norm_num
    rw [hsplit]
    have h1 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) ≤ sc.T ^ ((2 : ℝ) / 729) :=
      Real.rpow_le_rpow (by positivity) w957186 (by norm_num)
    have h2 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) = (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((729 * K + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
      push_cast at h
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    have h4 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg w404670.le _)

end w920300.Filter.w065548.w872074
