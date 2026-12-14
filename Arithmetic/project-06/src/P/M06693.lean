import P.M55195

namespace w439130.w906888.w487073
open NumberField Module

private theorem w904142 (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F := by
  unfold w836812
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem w131588 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem w638647 : w155274 := by
  intro F _ _
  have hd := w131588 F
  have hD : 1 ≤ 1 + w836812 F := by linarith [w904142 F]
  refine ⟨by simp [w067547, w697787], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold w067547
    linarith [one_le_pow₀ (n := B) hd]
  · unfold v088870 w067547
    ring
  · unfold w067547
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end w439130.w906888.w487073
