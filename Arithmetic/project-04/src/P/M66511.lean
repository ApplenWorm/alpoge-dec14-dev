import P.M61363
import P.M03153

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w696982

private lemma w124187 {N : ℕ} (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w491855 {N : ℕ} {φ : ℂ → v506607 N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => w142498 (φ y)) x := by
  unfold w142498
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have w795422 : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have w588651 : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (w795422.mul w795422).add (w588651.mul w588651)

private lemma w069511 {N : ℕ} : ContDiff ℝ 2 (w142498 : v506607 N → ℝ) := by
  unfold w142498
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma w584023 {N : ℕ} {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact w573381 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold w142498
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w814997 {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : w292380 (f₁ - f₂) z v = w292380 f₁ z v - w292380 f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [w292380, this]
  simp
  ring

private lemma w006966 (hL : w566298) (c d : ℝ) (z : ℂ) :
    w292380 ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have w387345 : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 w387345 hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (w142498 : v506607 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [w142498]
  have hl : w292380 (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (v506607 1) w142498 _ z 1 (w069511.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [w142498]
  rw [hd, hl]
  simp

theorem w336205 (hL : w566298) (hG : w915377) (w147088 : w104547) {N : ℕ}
    {S : Set (v506607 N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → v506607 N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (w044020 : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (w687821 : ∀ z ∈ ball (0 : ℂ) R, w189011 (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ w142498 (exp (h z) • g z) ∧ w142498 (exp (h z) • g z) ≤ N := by
  have w005232 : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ w044020 z hz)
  have w453817 : ∀ z ∈ ball (0 : ℂ) R, 0 < w142498 (g z) := fun z hz => w584023 (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (w142498 (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with w059655
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (w142498 (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (w453817 _ (hmem ζ hζ))).comp
        (f := fun ζ => w142498 (g ((r : ℂ) * ζ))) (w491855 h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := w147088 f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have w795422 : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (w142498 (g z)) := by
    intro z hz
    have w922698 : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ w922698)
    have w505982 : (r : ℂ) * (z / r) = z := by field_simp
    simp only [w059655, w505982, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → v506607 N := fun z => exp (h z) • g z with w540422
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (w005232 hz))
  have w779249 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have w119893 : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (w779249 z (ball_subset_closedBall hz)).differentiableWithinAt
  have w330288 : ∀ z, w142498 (G z) = Real.exp (2 * (h z).re) * w142498 (g z) := by
    intro z
    rw [w540422, w124187, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have w914767 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < w142498 (G z) := fun z hz => by
    rw [w330288]; exact mul_pos (Real.exp_pos _) (w453817 z (w005232 hz))
  have w825584 : ∀ z ∈ sphere (0 : ℂ) r, w142498 (G z) = 1 := by
    intro z hz
    have hp := w453817 z (w005232 (sphere_subset_closedBall hz))
    rw [w330288, w795422 z hz, show 2 * (-(1 / 2) * Real.log (w142498 (g z))) = -Real.log (w142498 (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have w721131 : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (w779249 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ w142498 (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [w825584 w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (w142498 (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with w895335
  have w114966 : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have w623877 : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (w142498 (G z))) z := by
    intro z hz
    have w568790 : ContDiffAt ℝ 2 G z :=
      ((w119893.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (w069511.contDiffAt.comp z w568790).log (w914767 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (w623877 z hz).sub (w114966 z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, w292380 v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have w748697 : G z ≠ 0 := fun h0 => by simpa [h0, w142498] using w914767 z hz'
    rw [w895335, w814997 (w623877 z hz) (w114966 z), w006966 hL]
    have w009678 : ContDiffAt ℝ 2 (fun w : v506607 N => Real.log (w142498 w)) (G z) :=
      w069511.contDiffAt.log (w914767 z hz').ne'
    have w118007 : AnalyticAt ℂ G z := w119893.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (v506607 N) (fun w : v506607 N => Real.log (w142498 w)) G z 1 w009678 w118007
    have e2 := (((hG N 0).2 (G z) w748697).2 (fderiv ℂ G z 1)).1
    have w197245 : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have w694113 : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      w197245.deriv
    have w033666 := (((hG N 0).2 (g z) (hg0 z (w005232 hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have w574061 : w292380 (fun z => Real.log (w142498 (G z))) z 1 = w189011 (g z) (deriv g z) := by
      change w292380 ((fun w : v506607 N => Real.log (w142498 w)) ∘ G) z 1 = _
      rw [e1, e2, w694113]; exact w033666
    rw [w574061]
    linarith [w687821 z (w005232 hz')]
  have w700477 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [w895335, w825584 z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have w568790 : ContinuousOn G (closedBall 0 r) := fun z hz => (w779249 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((w069511.continuous.comp_continuousOn w568790)).log (fun z hz => (w914767 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have w159613 := w882431.w861488 hvc hcont hneg w700477
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := w159613 z hz'
    simp only [w895335, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (w142498 (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (w142498 (G z))) := Real.exp_le_exp.2 hle
      _ = w142498 (G z) := Real.exp_log (w914767 z hz')
  · change w142498 (G z) ≤ N
    unfold w142498
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (w721131 i z hz)
      _ = N := by simp

end w439130.w772194.w696982
