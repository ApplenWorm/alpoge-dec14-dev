import P.M40701

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

theorem w607951 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
      w965034.w069626 hfd hd hirr x y hy.ne'
  have w831488 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have w592869 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have w150875 : |α| ≤ v804937 f := w965034.w529157 hfd (by omega) w029106 w831488 w592869
  have hrR : |(x : ℝ) / y| ≤ v804937 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := w965034.w312723 hfd
      (by linarith : (1 : ℝ) ≤ v804937 f + 1) hrR (by linarith : |α| ≤ v804937 f
      + 1)
  rw [w592869, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have w573381 := w965034.w422515 (K := ℝ) hfd.le x y hY.ne'
  rw [w573381, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem w264667 {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
      w965034.w069626 hfd hd hirr x y hy.ne'
  have w831488 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have w372449 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have w541066 : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < v804937 f + 1 := by linarith
    have : (0 : ℝ) < v804937 f := by linarith
    positivity
  have w313712 : (1 : ℝ) ≤ |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ w541066]
  calc (1 : ℝ) ≤ |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := w313712
    _ ≤ (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) :=
        w607951 hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d * (y : ℝ) ^ d) := by ring

end w403962.w926509
