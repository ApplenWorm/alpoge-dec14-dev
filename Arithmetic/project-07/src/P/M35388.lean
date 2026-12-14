module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

theorem Matrix.w853103 {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (h2 : (2 : F) ≠ 0) {B M : Matrix n n F} (hB : B.det ≠ 0) (h : M * B = -(B * M)) :
    M.trace = 0 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have h1 : (M * B * B⁻¹).trace = M.trace := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have h3 : (B * M * B⁻¹).trace = M.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one]
  rw [h, Matrix.neg_mul, Matrix.trace_neg, h3] at h1
  have h4 : 2 * M.trace = 0 := by
    rw [two_mul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h4).resolve_left h2
