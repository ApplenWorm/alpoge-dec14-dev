module
public import P.M76334
public import P.M75980
public import P.M71103
public import P.M56445

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

theorem IsRat.w687812 {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [w560912.w064075, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.w179796 ξ 0 y
  rw [w560912.w352774] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem w956802 {z : A.M.F} {R' : ℝ} (h : w322661 z 1 R') : w904492.w327685 z ⌈R'⌉₊ := by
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

theorem w746688 (hA : d.w339979 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.w152852 z ∧ w904492.w327685 z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.v463997| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have w308160 : (0 : ℝ) ≤ l := by linarith
  have hy' := w883580.IsRat.w687812 hy l.toNNReal
  rw [Real.coe_toNNReal _ w308160] at hy'
  obtain ⟨z, hf, hm, hD, hd, w850081, -⟩ := w196591 hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, w956802 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg w308160 (w357961.w080701.v155653.IsRat.w046131 hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end w883580
