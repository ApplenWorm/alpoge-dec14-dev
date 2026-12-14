module
public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem w434082 (hp : p.Prime) (a b : R) :
    v978183 p a b = v978183 p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := w195487 hp a b
  have h₂ := w195487 hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem w802474 (hp : p.Prime) (a b c : R) :
    v978183 p a b + v978183 p (a + b) c = v978183 p b c + v978183 p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := w195487 hp a b
  have h₂ := w195487 hp (a + b) c
  have h₃ := w195487 hp b c
  have h₄ := w195487 hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem w252755 (hp : p.Prime) (a b c : R) :
    v978183 p (c * a) (c * b) = c ^ p * v978183 p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := w195487 hp (c * a) (c * b)
  have h₂ := w195487 hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem w911861 : w108579 := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (w434082 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (w802474 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (w252755 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, w339130, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end w439130.w611278.v160468
