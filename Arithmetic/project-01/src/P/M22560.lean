import P.M35822

noncomputable section

open Filter Topology Metric
open scoped ContDiff NNReal

namespace w439130.w772194.v795747.w583990

variable {N R : ℕ}

private theorem w752841 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : ‖A‖ < 1) : (1 - A).IsInvertible := by
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem w798399 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ)
    (X : v506607 N × v506607 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)))
    (y : v506607 N) (c : v506607 R) (hy : ‖y‖ < T) (hc : ‖c‖ < ρ) : AnalyticAt ℂ X (y, c) := by
  obtain ⟨hfix, hlt, -, hlip⟩ := hX y c hy hc
  set x₀ := X (y, c)
  let f : (v506607 N × v506607 R) × (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) → Fin N → C(Set.Icc (0 : ℝ) 1, ℂ) :=
    fun q => q.2 - w864734.w634882 F q.1 q.2
  have hf : ContDiffAt ℂ ω f ((y, c), x₀) :=
    (analyticAt_snd.sub (w864734.w333725 F ((y, c), x₀))).contDiffAt
  have hP : DifferentiableAt ℂ (w864734.w634882 F (y, c)) x₀ :=
    ((w864734.w333725 F ((y, c), x₀)).comp
      (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun x => ((y, c), x)) x₀)).differentiableAt
  have h₁ : HasFDerivAt (fun x => f ((y, c), x))
      (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (v506607 N × v506607 R) _) x₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (y, c) x₀)
  have h₂ : HasFDerivAt (fun x => f ((y, c), x)) (1 - fderiv ℂ (w864734.w634882 F (y, c)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub hP.hasFDerivAt
  have hnorm : ‖fderiv ℂ (w864734.w634882 F (y, c)) x₀‖ < 1 := by
    have := norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) hlip
    refine this.trans_lt ?_
    norm_num
  have hinv : (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (v506607 N × v506607 R) _).IsInvertible := by
    rw [h₁.unique h₂]; exact w752841 _ hnorm
  have w153357 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hf.contDiffAt_implicitFunction w153357 hinv
  have w547274 := hf.implicitFunction_apply_self w153357 hinv
  have w000881 := hf.eventually_apply_implicitFunction w153357 hinv
  have w029106 : f ((y, c), x₀) = 0 := sub_eq_zero.2 hfix.symm
  simp only [w029106] at w000881
  have hball : ∀ᶠ p in 𝓝 (y, c), hf.implicitFunction w153357 hinv p ∈ ball (0 : Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) (T + 1) :=
    hψ.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [w547274]; exact mem_ball_zero_iff.2 hlt))
  have hy' : ∀ᶠ p in 𝓝 (y, c), ‖p.1‖ < T ∧ ‖p.2‖ < ρ :=
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hc)
  have heq : hf.implicitFunction w153357 hinv =ᶠ[𝓝 (y, c)] X := by
    filter_upwards [w000881, hball, hy'] with p hp hb ⟨h1, h2⟩
    obtain ⟨-, -, huniq, -⟩ := hX p.1 p.2 h1 h2
    exact huniq _ (mem_ball_zero_iff.1 hb).le (sub_eq_zero.1 hp).symm
  exact hψ.analyticAt.congr heq

end w439130.w772194.v795747.w583990
