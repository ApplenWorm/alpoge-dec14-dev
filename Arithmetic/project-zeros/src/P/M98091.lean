module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace w883580

theorem w058440 {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (w147088 : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (w464893 : l ^ 2 ≤ P) (w011886 : Real.log P ≤ L) (w809222 : 3 ≤ k) (w394241 : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(Real.log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w831488 : (1 : ℝ) ≤ L := by linarith
  have w833054 : L ^ 2 ≤ S := le_trans (pow_le_pow_right₀ w831488 (by norm_num)) w147088
  have w061574 : L ^ 3 ≤ S := le_trans (pow_le_pow_right₀ w831488 (by norm_num)) w147088
  have w707643 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  have w368817 : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
  have w327424 : 4 * S ^ 2 ≤ S ^ 60 := by
    have h : S ^ 60 = S ^ 58 * S ^ 2 := by ring
    rw [h]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 2]
  have w285604 : 4 * S ^ 2 ≤ l := le_trans w327424 hl
  have w951782 : 100 ≤ l := by nlinarith
  have w308160 : 0 < l := by linarith
  have hll : l ≤ l ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hP0 : 0 < P := by linarith
  have w823810 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hsq : √(Real.log P) ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have w794563 : 4 * k * √(Real.log P) ≤ l := by
    have h : k * √(Real.log P) ≤ L ^ 2 * L :=
      mul_le_mul w394241 hsq (Real.sqrt_nonneg _) (by positivity)
    have h3 : L ^ 2 * L = L ^ 3 := by ring
    nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one hP0]
    calc 4 * k * l * √(Real.log P) = l * (4 * k * √(Real.log P)) := by ring
      _ ≤ l * l := mul_le_mul_of_nonneg_left w794563 w308160.le
      _ = l ^ 2 := by ring
      _ ≤ P := w464893
  · rw [inv_eq_one_div, div_le_div_iff₀ w308160 (by positivity)]
    linarith
  · have h2 : 10000 ≤ S ^ 2 := by nlinarith
    have w911673 : S ^ 2 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h7 : S ^ 7 = S ^ 6 * S := by ring
    rw [h7]
    nlinarith

end w883580
