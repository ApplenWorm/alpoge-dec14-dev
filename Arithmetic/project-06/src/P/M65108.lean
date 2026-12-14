import P.M34861
import P.M40062

namespace w439130.w660845.w517469
open w906888 Module

def w091420 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * w093581 F ≤ J → w509073 F (Fin 5) (Fin 2) 2 1 k B J

theorem w077420 (F : Type) [Field F] [NumberField F] : w697787 F ≤ w093581 F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end w439130.w660845.w517469
