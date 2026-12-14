module

public import P.M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

theorem w089271 {sc : w816080} (w890153 : w648824.w841544 sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem w250139 {sc : w816080} (w890153 : w648824.w841544 sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (w089271 w890153).trans (Real.rpow_le_rpow_of_exponent_le w857782 hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add w404670]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg w404670.le _)

theorem w380527 {sc : w816080} (k : ℕ) : w648824.v670591 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem w170040 {sc : w816080} (w890153 : w648824.w841544 sc) :
    sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 / 200 ∧ 1 / sc.T ≤ w648824.v670591 sc 6 / 200 ∧
      w648824.v670591 sc 6 ≤ w648824.v670591 sc 7 / 200 ∧ w648824.v670591 sc 1 ≤ w648824.v670591 sc 7 / 200 ∧
      1 / sc.T ≤ w648824.v670591 sc 7 / 200 ∧ w648824.v670591 sc 6 ≤ 1 / 8 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have w574061 : sc.T ^ (1 / 1000 : ℝ) * w648824.v670591 sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [w380527, ← Real.rpow_add w404670]
    norm_num
  have w727708 : w648824.v670591 sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [w380527]; norm_num
  have w586233 : w648824.v670591 sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [w380527]; norm_num
  have e1 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [w380527]; norm_num
  have g1 := w250139 w890153 (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := w250139 w890153 (a := 1 / 729) (b := 1) (by norm_num)
  have w731638 := w250139 w890153 (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have w969539 := w250139 w890153 (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have w120277 := w250139 w890153 (a := 1 / 2187) (b := 1) (by norm_num)
  have w393090 := w250139 w890153 (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at w393090
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w574061, w727708]; linarith
  · rw [hinv, w727708]; linarith
  · rw [w727708, w586233]; linarith
  · rw [e1, w586233]; linarith
  · rw [hinv, w586233]; linarith
  · rw [w727708]; linarith

end w920300.v173046.w658928
