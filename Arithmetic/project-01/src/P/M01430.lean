import P.M47487

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace w675311.w776185.v575289
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)
theorem w613721 : ContDiff ℝ ∞ (v034485 : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L v034485 X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp w613721)
theorem w120805 : ContDiff ℝ ∞ G.w076561 := ContDiff.sum fun _ _ => term G _ _
theorem w991914 : ContDiff ℝ ∞ G.w128196 := (ContDiff.sum fun _ _ => term G _ _).neg
theorem w009437 : ContDiff ℝ ∞ G.w136914 :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem v460242 {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem w342984 {X Y : E n →L[ℝ] E n} (h : v034485 X = v034485 Y) : G.w076561 X = G.w076561 Y ∧ G.w128196 X = G.w128196 Y := by
  unfold w451715.w076561 w451715.w128196
  rw [h]
  exact ⟨rfl, rfl⟩
theorem w632751 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w317159 f y = G.w317159 f' y := by
  unfold w451715.w317159 v024928
  rw [h.fderiv_eq]
end w675311.w776185.v575289
