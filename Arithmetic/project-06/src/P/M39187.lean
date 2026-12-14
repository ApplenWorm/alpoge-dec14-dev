module
public import P.M84541

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem w530009 (τ : ℍ) : w508455 τ 1 one_ne_zero = w177084 τ := by
  unfold w508455 w177084
  congr 1
  exact one_mul _

private theorem w862044 (τ : ℍ) :
    w235363 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [w235363, ← w530009, w080046]
  field_simp

private theorem w921801 (τ : ℍ) :
    w325411 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [w325411, ← w530009, w311070]
  field_simp

private theorem w697727 (τ : ℍ) :
    w062041 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [w062041, w862044, w921801,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem w506107 : w207341 := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [w383786, w697727, w862044, w949631, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end w387988
