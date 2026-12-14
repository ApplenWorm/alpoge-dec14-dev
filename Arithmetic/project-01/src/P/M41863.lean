import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.w906888

namespace w299028

private lemma w625653 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w463900 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end w299028

theorem w307716 (hC : w495716) : w299028 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, w463900⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w760782 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := w299028.w625653 q r hr
  have w586911 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      w717789 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold w717789
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have w651658 : w717789 F * (2 + Real.log ((q : ℝ) + 1)) ≤ w717789 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : w717789 F * (100 * ((q : ℝ) + r) ^ 5) ≤ w202772 q r F H := by
    unfold w202772
    rw [show (1 + Real.log (finrank ℚ F) + w836812 F) = w717789 F from rfl]
    nlinarith
  exact (w463900 q).trans (w586911.trans (w651658.trans step3))

end w439130.w906888.w042895.v999155
