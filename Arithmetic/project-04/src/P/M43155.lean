module
public import P.M72242
public import P.M84541

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real

theorem w411930 (τ : ℍ) : w177084 τ = w508455 τ 1 one_ne_zero := by
  simp [w177084, w508455]

theorem w190058 (τ : ℍ) : w235363 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [w235363, w411930, w080046]
  ring

theorem w491752 (τ : ℍ) : w325411 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [w325411, w411930, w311070]
  ring

theorem w717956 (τ : ℍ) :
    w062041 τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [w062041, w190058, w491752, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem w803799 (τ : ℍ) : w062041 τ ≠ 0 := by
  rw [w717956]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end w387988
