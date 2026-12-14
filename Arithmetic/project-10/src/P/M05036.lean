module
public import P.M83014

@[expose] public section

namespace w387988

open WeierstrassCurve

private lemma w868356 (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * w026787 A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * w026787 A B ![x, 1] 1 =
        4 * (w160820 A B : ℚ) := by
  simp only [w026787, w160820, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma w805002 (A B : ℤ) (hD : w160820 A B ≠ 0) (x : ℚ)
    (hV : w026787 A B ![x, 1] 1 = 0) : w026787 A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := w868356 A B x
  rw [hU, hV] at h
  have : (w160820 A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma w906093 (A B : ℤ) (x : ℚ) :
    w026787 A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [w026787]

private lemma w876748 (A B : ℤ) (x : ℚ) :
    w026787 A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [w026787]

private lemma w635766 {A B : ℤ} {x y : ℚ}
    (h : (w923474 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [w923474] at h1
  linear_combination h1

theorem w867372 : w657579 := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : w131508 A B)).xRep = (1 : ℚ) • w026787 A B (0 : w131508 A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [w026787]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := w635766 h
    by_cases hn : y = (w923474 A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, w923474] at hn
        linarith
      have hV : w026787 A B ![x, 1] 1 = 0 := by
        rw [w906093, ← hy, hy0]
        ring
      have hU := w805002 A B hD x hV
      refine ⟨(w026787 A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, w923474, hy0]
      have hV : w026787 A B ![x, 1] 1 ≠ 0 := by
        rw [w906093, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(w026787 A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [w876748, w906093]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [w923474, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end w387988
