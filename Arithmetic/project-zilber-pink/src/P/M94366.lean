module
public import P.M10965

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Real
noncomputable section
namespace w883580.Field.v690086

theorem w614371 {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (w800729 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (w387345 : √x ≤ m) (hms : (m : ℝ) < √x + 1) (w512847 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          w873176 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have w399197 := w949344 (κ := w873176)
    (fun y₀ y₁ h₀ h₁ => w365342 h₀ h₁) hx0 hlo hhi w512847
  rw [w698191, w698191, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) w399197
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨w555552, w430599⟩ := w800729 p
  set A := w873176 (x / p) / x
  set B := w873176 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := w873176 (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy w555552
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right w430599 hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end w883580.Field.v690086
