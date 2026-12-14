import P.M10298
import P.M55267
import P.M98016
import P.M49435
set_option autoImplicit false

open Module
theorem w249175.P.val (he : w249175.v931748) : w249175.w026662 := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : w249175.P.w622014.w179820 F := fun _ n _ h => w249175.P.w793557.w265827 n h
  have hL : w249175.P.w622014.w357067 F := fun _ _ h => w955610.w074820 h
  refine ⟨fun p v h => ?_, fun z m z0 P v w573381 => ?_⟩
  · obtain ⟨a, π, w837908, w553975, b⟩ := w249175.P.w622014.val (algebraMap F w249175.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => w837908 (Subtype.ext e), w553975, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := w249175.P.w622014.w538610 (algebraMap F w249175.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v w573381
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F w249175.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))
