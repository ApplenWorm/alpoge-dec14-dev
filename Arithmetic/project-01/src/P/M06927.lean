module

public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem w977662 :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - v978183 p (X (0, 0)) (X (1, 0)) := by
  have key := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittAdd, WittVector.wittAdd_zero, w195487 hp.out] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

private theorem w667798 :
    WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have key := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittMul, WittVector.wittMul_zero] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

theorem w835123 : w592181 := by
  intro p _ K _ _
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [WittVector.add_coeff, w977662, WittVector.peval, map_sub, ← AlgHom.coe_toRingHom,
      w339130]
    simp [Function.uncurry]
  · rw [WittVector.mul_coeff, w667798]
    simp [WittVector.peval, Function.uncurry]

end w439130.w611278.v160468
