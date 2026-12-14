module

public import P.M62941
public import P.M52888
public import P.M99787

@[expose] public section

namespace w387988.w206840

open w351061

private theorem w588564 {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem w732070 : w562013 := by
  intro w775088 F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (w775088 F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← w588564 τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have w462571 := w387988.w773028 (t : F) 2
  have hmul := w387988.w748277 (x - y) (τ (x - y))
  have hsub := w387988.w727055 x y
  rw [hsq, Nat.cast_ofNat] at w462571
  rw [w552640 F τ] at hmul
  have w463900 := Real.log_two_lt_d9
  push_cast
  linarith

end w387988.w206840
