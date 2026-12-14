import Mathlib

namespace w439130.w906888

theorem w336517 {a k n₀ w : ℕ} {B D L h : ℝ} (ha : 1 ≤ a) (hk : 16 * a ≤ k) (hn : n₀ + 1 ≤ k) (hw : w ≤ k)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 1 ≤ L) (hh : 4 * (k * (D + 1) * (B + 1)) * L ≤ h) :
    0 < 8 * a * h ∧ L ≤ h ∧ B * L ≤ 8 * a * h ∧ (h + L) / (8 * a * h) * a ≤ 1 / 4 ∧
      (h + L) / (8 * a * h) * n₀ + 1 / k ≤ (n₀ + 1 : ℕ) * ((h - L) / (8 * a * h)) ∧
      D * (1 + L) + 2 * w * (h + L) ≤ k * (8 * a * h) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk' : (16 : ℝ) * a ≤ k := by exact_mod_cast hk
  have hn' : (n₀ : ℝ) + 1 ≤ k := by exact_mod_cast hn
  have hw' : (w : ℝ) ≤ k := by exact_mod_cast hw
  have w578897 : (16 : ℝ) ≤ k := by linarith
  have hP1 : (k : ℝ) ≤ k * (D + 1) * (B + 1) := by
    have : (1 : ℝ) ≤ (D + 1) * (B + 1) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP2 : 16 * (D + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (D + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    nlinarith
  have w169846 : 16 * (B + 1) ≤ k * (D + 1) * (B + 1) := by
    have : (B + 1) ≤ (D + 1) * (B + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  have w262360 : (0 : ℝ) ≤ L := by linarith
  have w394241 : 4 * k * L ≤ h := le_trans (by nlinarith) hh
  have hDL : 64 * (D + 1) * L ≤ h := le_trans (by nlinarith) hh
  have w482950 : 64 * (B + 1) * L ≤ h := le_trans (by nlinarith) hh
  have w998525 : L ≤ h := by nlinarith
  have w767044 : 0 < h := by linarith
  have w513829 : 0 < 8 * a * h := by positivity
  refine ⟨w513829, w998525, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ w513829]
    nlinarith
  · have w532320 : (0 : ℝ) < k := by linarith
    have e : (h + L) / (8 * a * h)    * n₀ + 1 / k = (n₀ * (h + L) + 8 * a * h / k) / (8 * a * h) := by
      field_simp
    rw [e, mul_div_assoc', div_le_div_iff_of_pos_right w513829]
    have h1 : 8 * a * h / k ≤ h /     2 := by
      rw [div_le_iff₀ w532320]
      nlinarith
    push_cast
    nlinarith
  · have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have e1 : D * (1 + L) ≤ h := by nlinarith [mul_le_mul_of_nonneg_left hL hD]
    have e2 : 2 * w * (h + L) ≤ 4 * k * h := by nlinarith [mul_le_mul_of_nonneg_left w998525 hw0]
    have w407437 : (0 : ℝ) ≤ k * h := by positivity
    have w694113 : 8 * k * h ≤ k * (8 * a * h) := by nlinarith [mul_le_mul_of_nonneg_left ha' w407437]
    nlinarith

end w439130.w906888
