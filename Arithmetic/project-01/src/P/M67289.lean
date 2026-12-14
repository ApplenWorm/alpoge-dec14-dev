import Mathlib
set_option autoImplicit false

namespace w675311.w776185.w556393
open scoped ContDiff
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem w942729 {Γ : (E →L[ℝ] E) → V →L[ℂ] V} (g : ContDiff ℝ ∞ Γ) {τ : E → E} {φ : E → ℂ} {u : E → V} {y : E} (a : ContDiffAt ℝ ∞ τ y) (b : ContDiffAt ℝ ∞ φ y)
    (c : ContDiffAt ℝ ∞ u (τ y)) : ContDiffAt ℝ ∞ (fun z => φ z • Γ (fderiv ℝ τ z) (u (τ z))) y :=
  b.smul ((((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp g).contDiffAt.comp y (a.fderiv_right (m := ∞) le_rfl)).clm_apply (c.comp y a))
end w675311.w776185.w556393
