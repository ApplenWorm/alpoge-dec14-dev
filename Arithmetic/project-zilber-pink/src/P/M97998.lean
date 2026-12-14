module
public import P.M82896
public import P.M75980
public import P.M71103
public import P.M56445

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.w687812 {w : w178017 L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem w956802 {w : w178017 L} {z : w.W.M.F} {R' : ℝ} (h : w322661 z 1 R') : w904492.w327685 z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem w746688 (w : w178017 L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.w152852 z ∧ w904492.w327685 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.v463997| ≤ 2 ∧
      w.v319926 z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have w308160 : (0 : ℝ) ≤ l := by linarith
  have w221876 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (w322504.w553964 (M := w.W.M)) h2
    rw [w322504.w629957, w322504.w038050, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.w687812 hy l.toNNReal
  rw [Real.coe_toNNReal _ w308160] at hy'
  obtain ⟨z, hf, hm, hD, hd, w850081, -⟩ := w196591 w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, w956802 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg w308160 w221876
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end w883580.Field.v690086
