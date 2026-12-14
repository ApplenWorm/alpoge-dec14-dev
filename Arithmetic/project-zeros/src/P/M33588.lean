module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086.w456370

theorem w937378 {w809109 R B B₁ κ : ℝ} (hc : 100 ≤ w809109) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (w169478 : κ ≤ 1) :
    w809109 + w809109 * (2 * w809109 * R + 4) * Real.log (2 * (2 * w809109 * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (w809109 * (4 * w809109 * R + 10) * Real.log (2 * (4 * w809109 * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (w809109 * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * w809109 ^ 3 * R * Real.log (100 * w809109 * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < w809109 := by linarith
  have w221876 : 0 < R := by linarith
  have hcR : 100 ≤ w809109 * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * w809109 * R + 4), hrw (4 * w809109 * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have w453659 : 3 ≤ D := by linarith
  set X := 100 * w809109 * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * w809109 * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a w350689 w158765
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have w555566 : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have w831488 : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨w439430, l1⟩ := hbound (2 * w809109 * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨w235490, w079641⟩ := hbound (4 * w809109 * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨w021614, w166225⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * w809109 * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * w809109 * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have w257914 : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : w809109 ≤ w809109 * L ^ 2 := by nlinarith
  have t1 : w809109 * (2 * w809109 * R + 4) * a1 ^ 2 ≤ w809109 * (2 * w809109 * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : w809109 * (4 * w809109 * R + 10) * a2 ≤ w809109 * (4 * w809109 * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have w823203 : w809109 * R * a3 ≤ w809109 * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (w809109 * R) ≤ w809109 * (w809109 * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have w748634 : w809109 * L ^ 2 * (10 * w809109 * R + 2 * R + 25) ≤ w809109 * L ^ 2 * (100 * w809109 ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, w823203, w748634]

theorem w035631 {w809109 E κ δ : ℝ} (hc : 100 ≤ w809109) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (w407098 : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((w809109 + 1) * E + 3 * δ) + (w809109 * E + 3 * δ) + 2 * ((w809109 + 1) * κ + 3 * δ) ≤
      10 * w809109 * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end w883580.Field.v690086.w456370
