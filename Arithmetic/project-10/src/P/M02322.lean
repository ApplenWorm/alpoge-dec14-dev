module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem w900264 : w629803 := by
  intro g γ s hs
  have hinj : Set.InjOn (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) (UpperHalfPlane.coe '' s) :=
    .image_of_comp <| by simp
  have main := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (Set.forall_mem_image.mpr fun z _ ↦
      (hasStrictFDerivAt_smul (γ : GL (Fin 2) ℝ) z).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ‖g (ofComplex w)‖ₑ ^ 2)
  have w102701 : UpperHalfPlane.coe '' ((fun τ ↦ γ • τ) '' s) =
      (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) '' (UpperHalfPlane.coe '' s) := by
    simp [Set.image_image, ModularGroup.sl_moeb]
  unfold w570503
  rw [w102701, main]
  apply setLIntegral_congr_fun hs
  rintro _ ⟨τ, -, rfl⟩
  simp [ModularForm.SL_slash_apply, det_smulFDeriv]
  rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm]

end w387988
