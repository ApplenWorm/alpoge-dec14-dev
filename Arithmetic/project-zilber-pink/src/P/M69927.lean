import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.RingTheory.Complex

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace w439130.w906888

private theorem w063136 (c : ℂ) :
    LinearMap.det (LinearMap.mulRight ℝ c) = ‖c‖ ^ 2 := by
  have h : LinearMap.mulRight ℝ c = Algebra.lmul ℝ ℂ c := by
    ext x
    simp [mul_comm]
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

private theorem w406134 {F : Type*} [Field F] (y : mixedSpace F) :
    LinearMap.mulRight ℝ y =
      LinearMap.prodMap
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.1 w)).comp (LinearMap.proj w))
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.2 w)).comp (LinearMap.proj w)) :=
  LinearMap.ext fun _ => rfl

private theorem w272361 {F : Type*} [Field F] [NumberField F] (y : mixedSpace F) :
    |LinearMap.det (LinearMap.mulRight ℝ y)| = mixedEmbedding.norm y := by
  rw [w406134, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi,
    mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [LinearMap.det_mulRight, w063136, abs_mul, Finset.abs_prod, abs_pow,
    abs_norm, mult_isReal, mult_isComplex, pow_one]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isComplex w.2]

theorem w095189 {F : Type*} [Field F] [NumberField F] {y : mixedSpace F}
    (hy : mixedEmbedding.norm y ≠ 0) (s : Set (mixedSpace F)) :
    volume ((· * y) ⁻¹' s) * ENNReal.ofReal (mixedEmbedding.norm y) = volume s := by
  have w557112 : LinearMap.det (LinearMap.mulRight ℝ y) ≠ 0 := by
    rw [← abs_ne_zero, w272361]
    exact hy
  have hpos : 0 < mixedEmbedding.norm y := lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm
  have h := MeasureTheory.Measure.addHaar_preimage_linearMap volume w557112 s
  rw [abs_inv, w272361] at h
  change volume ((LinearMap.mulRight ℝ y) ⁻¹' s) * _ = _
  rw [h, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hy,
    ENNReal.ofReal_one, one_mul]

end w439130.w906888
