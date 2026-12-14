import P.M01500

open NumberField Module
noncomputable section
namespace w439130.w906888.w735106.v105787

namespace w604267

theorem w322940 (F : Type) [Field F] [NumberField F] :
    Real.log (w281795 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w281795
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem w001438 (F : Type) [Field F] [NumberField F] : 0 < w281795 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w281795
  positivity

end w604267

open w604267 in
theorem w958677 (h : w249830) : w674572 := by
  intro F _ _ B k J hk w513829
  obtain ⟨hb, hmono, -, w800715, -⟩ := h F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (w368313 k) := Nat.cast_nonneg _
  have hq : (w096240 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (w368313 k) + 1) := by
    simp only [w096240, w368313]
    push_cast
    ring
  have w094685 : 100 * ((B (w368313 k) : ℝ) + 1) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (w368313 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have w423175 : 100 * (k : ℝ) ≤ w096240 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have w146387 : 1 ≤ w096240 B k := by
    have : (1 : ℝ) ≤ w096240 B k := by linarith
    exact_mod_cast this
  have w393422 := w800715 (w096240 B k) 1 w146387
  rw [pow_one] at w393422
  have hab : 0 ≤ Real.log (finrank ℚ F) * w836812 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + w836812 F ≤ (1 + Real.log (finrank ℚ F) + w836812 F) := by
    nlinarith
  have w681560 : (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤ J := by
    linarith
  have w158248 : 100 * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
      (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w632629 : 0 < J := by linarith
  have hμ := w001438 F
  have w196687 := w322940 F
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have w320922 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * w281795 F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have w831488 : Real.log (9 * w281795 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + w836812 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, w632629, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (w836812 F) := Real.one_le_exp hb
    unfold w281795
    nlinarith
  · have hle : B (w368313 k) ≤ w096240 B k := by
      have : (B (w368313 k) : ℝ) ≤ w096240 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (w368313 k) : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) ≤
        (w096240 B k : ℝ) * (1 + Real.log (finrank ℚ F) + w836812 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

end w439130.w906888.w735106.v105787
