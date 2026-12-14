module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open MvPolynomial WittVector

private theorem w339130 {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (v978183 p a b) = v978183 p (f a) (f b) := by
  simp [v978183, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem v141679 : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem w977662 (hc : w931175) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + v978183 p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (v141679 p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem w667798 :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (v141679 p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem w546978 : w582316 := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, w977662 p hc, peval, Function.uncurry, w339130]
  · simp [mul_coeff, w667798 p, peval, Function.uncurry]

end w439130.w250134.v370472
