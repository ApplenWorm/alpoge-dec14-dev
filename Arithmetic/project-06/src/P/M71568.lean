module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace w387988

open scoped NNReal

theorem w788690 {ι : Type*} [Finite ι] (e : ι → ℕ) (he : ∀ k, 0 < e k)
    (a : ι → ℝ≥0) (k : ι) : a k ≤ (⨆ j, a j ^ ((1 : ℝ) / e j)) ^ e k := by
  have hk : (e k : ℝ) ≠ 0 := by exact_mod_cast (he k).ne'
  have h1 : a k = (a k ^ ((1 : ℝ) / e k)) ^ e k := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hk, NNReal.rpow_one]
  have hb : BddAbove (Set.range fun j => a j ^ ((1 : ℝ) / e j)) :=
    (Set.finite_range _).bddAbove
  calc a k = (a k ^ ((1 : ℝ) / e k)) ^ e k := h1
    _ ≤ (⨆ j, a j ^ ((1 : ℝ) / e j)) ^ e k :=
      pow_le_pow_left₀ zero_le (le_ciSup hb k) _

theorem w322976 {ι : Type*} [Finite ι] (e : ι → ℕ) (a : ι → ℝ≥0)
    (ha : ∀ k, a k ≤ 1) : (⨆ j, a j ^ ((1 : ℝ) / e j)) ≤ 1 := by
  exact ciSup_le' fun j => NNReal.rpow_le_one (ha j) (by positivity)

end w387988
