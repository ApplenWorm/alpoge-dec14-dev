module
public import P.M01398

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem w342464 (hp : 5 ≤ p) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (w513829 : J.trace = 0) : ∃ a : ZMod p, (a = 1 ∨ a = 2) ∧ (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J).det ≠ 0 := by
  have hJ' : J 0 0 + J 1 1 = 0 := by rwa [Matrix.trace_fin_two] at w513829
  have key : ∀ a : ZMod p, (a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J).det = a ^ 2 + J.det := by
    intro a
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, not_false_eq_true,
      one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero, zero_add]
    linear_combination a * hJ'
  by_contra h
  push Not at h
  have h1 := h 1 (Or.inl rfl)
  have h2 := h 2 (Or.inr rfl)
  rw [key] at h1 h2
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination h2 - h1
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by norm_num) h3
  omega

end w387988
