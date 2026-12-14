module

public import P.M19124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w398332

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w868868 {m k d : ℕ} (w453312 : k + (d + 1) = m) :
    w559094 m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * w559094 m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - w559094 m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * w559094 m k := by
    unfold w559094
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold w559094
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem w544415 {sc : w816080} (hT : w648824.w841544 sc) :
    w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ∧ 2 / sc.T ≤ w648824.v670591 sc 6 ∧ 0 ≤ w648824.v670591 sc 6 := by
  obtain ⟨w798747, -, -⟩ := hT
  have w216720 : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) w798747
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w216720
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  unfold w648824.v670591
  refine ⟨Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num), ?_, Real.rpow_nonneg w404670.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [w216720])).2 (by linarith only [w216720])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one w404670.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 w404670.le

end w920300.v193216.w058697.w398332
