import P.M96740

noncomputable section

open Set Filter Topology Polynomial

namespace w439130.w705092.w823593.w412168

private lemma w369653 {d : ℕ} (b : Fin d → ℂ) (z : ℂ) :
    (v730958 b).eval z = z ^ d + ∑ j, b j * z ^ (j : ℕ) := by
  simp [v730958, eval_finsetSum]

private lemma w067127 {q r : ℂ → ℂ} {w₀ q' : ℂ} (hq : HasDerivAt q q' w₀)
    (w190203 : q w₀ = 0) (hr : ContinuousAt r w₀) (hr0 : r w₀ ≠ 0) :
    HasDerivAt (fun w => q w / r w) (q' / r w₀) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hq ⊢
  have w784412 : slope (fun w => q w / r w) w₀ = fun w => slope q w₀ w / r w := by
    funext w
    simp only [slope_def_field, w190203, zero_div, sub_zero]
    ring
  rw [w784412]
  exact hq.div (hr.tendsto.mono_left nhdsWithin_le_nhds) hr0

theorem w337626 {d : ℕ} {c F : ℂ → Fin d → ℂ} {w₀ : ℂ}
    (hc : DifferentiableAt ℂ c w₀) (hF : ContinuousAt F w₀)
    (hFc : ∀ᶠ w in 𝓝 w₀, v730958 (c w) = ∏ i, (X - C (F w i)))
    (hinj : Function.Injective (F w₀)) : DifferentiableAt ℂ F w₀ := by
  rw [differentiableAt_pi]
  intro i
  set z₀ := F w₀ i with hz₀
  have hcj : ∀ j, DifferentiableAt ℂ (fun w => c w j) w₀ := differentiableAt_pi.1 hc
  have w504469 : ∀ j, ContinuousAt (fun w => F w j) w₀ := fun j =>
    (continuous_apply j).continuousAt.comp hF
  set q : ℂ → ℂ := fun w => (v730958 (c w)).eval z₀ with w072005
  set r : ℂ → ℂ := fun w => ∏ j ∈ Finset.univ.erase i, (z₀ - F w j) with w350856
  have hq : DifferentiableAt ℂ q w₀ := by
    simp only [w072005, w369653]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun j _ => (hcj j).mul_const _)
  have hfac : ∀ᶠ w in 𝓝 w₀, q w = (z₀ - F w i) * r w := by
    filter_upwards [hFc] with w hw
    simp only [w072005, w350856, hw, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase _ (fun j => z₀ - F w j) (Finset.mem_univ i)).symm
  have hr : ContinuousAt r w₀ := by
    simp only [w350856]
    exact tendsto_finsetProd _ fun j _ => (continuousAt_const.sub (w504469 j) : ContinuousAt _ w₀)
  have hr0 : r w₀ ≠ 0 := by
    simp only [w350856]
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
    exact (Finset.ne_of_mem_erase hj) (hinj h).symm
  have w190203 : q w₀ = 0 := by
    have := hfac.self_of_nhds
    rw [this, hz₀, sub_self, zero_mul]
  have w421475 : ∀ᶠ w in 𝓝 w₀, r w ≠ 0 := hr.eventually_ne hr0
  have heq : (fun w => F w i) =ᶠ[𝓝 w₀] fun w => z₀ - q w / r w := by
    filter_upwards [hfac, w421475] with w hw hw'
    rw [hw, mul_div_cancel_right₀ _ hw']
    ring
  rw [heq.differentiableAt_iff]
  exact (differentiableAt_const _).sub
    (w067127 hq.hasDerivAt w190203 hr hr0).differentiableAt

end w439130.w705092.w823593.w412168
