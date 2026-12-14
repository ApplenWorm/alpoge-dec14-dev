import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w439130.w906888

theorem w229046 (F : Type*) [Field F] [NumberField F] :
    4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F < 36 ^ finrank ℚ F := by
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← card_add_two_mul_card_eq_rank] at hd ⊢
  set r₁ := nrRealPlaces F
  set r₂ := nrComplexPlaces F
  have hr : 1 ≤ r₁ + r₂ := by omega
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : (4 : ℝ) * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ r₂ ≤ 4 * (4 ^ r₁ * 40 ^ r₂) := by
    have : (convexBodyLTFactor F : ℝ) = 2 ^ r₁ * Real.pi ^ r₂ := by simp [convexBodyLTFactor, r₁, r₂]
    rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm r₁ 2, mul_comm r₂ 2, pow_mul, pow_mul, mul_assoc,
      mul_assoc]
    gcongr
    · norm_num
    · rw [← mul_pow]
      gcongr
      nlinarith
  have h2 : (9 : ℝ) ≤ 9 ^ r₁ * 32 ^ r₂ := by
    calc (9 : ℝ) ≤ 9 ^ (r₁ + r₂) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr
      _ = 9 ^ r₁ * 9 ^ r₂ := pow_add _ _ _
      _ ≤ 9 ^ r₁ * 32 ^ r₂ := by gcongr; norm_num
  have h3 : (36 : ℝ) ^ (r₁ + 2 * r₂) ≥ (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
    rw [pow_add, pow_mul]
    calc (36 : ℝ) ^ r₁ * (36 ^ 2) ^ r₂ ≥ 36 ^ r₁ * 1280 ^ r₂ := by gcongr; norm_num
      _ = (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
        rw [show (36 : ℝ) = 4 * 9 by norm_num, show (1280 : ℝ) = 40 * 32 by norm_num, mul_pow, mul_pow]; ring
  have h4 : (0 : ℝ) < 4 ^ r₁ * 40 ^ r₂ := by positivity
  nlinarith

end w439130.w906888
