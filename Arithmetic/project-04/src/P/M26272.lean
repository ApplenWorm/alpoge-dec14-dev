import Mathlib

open Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w813177.w925526

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma w618516 {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {x : ℝ}
    (hx : (x : ℂ) ∈ U) {F₁ F₂ : ℂ → E} (h₁ : DifferentiableOn ℂ F₁ U)
    (h₂ : DifferentiableOn ℂ F₂ U) (h : ∀ t : ℝ, (t : ℂ) ∈ U → F₁ t = F₂ t) : EqOn F₁ F₂ U := by
  refine (h₁.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (h₂.analyticOnNhd hU)
    hc.isPreconnected hx ?_
  have w000881 : ∀ᶠ t : ℝ in 𝓝[≠] x, F₁ t = F₂ t := by
    have : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ U :=
      (continuous_ofReal.tendsto x).eventually (hU.mem_nhds hx)
    exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun t ht => h t ht
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  exact ht.frequently w000881.frequently

private lemma w605799 {f : ℝ → E} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ F : ℂ → E, DifferentiableOn ℂ F (ball (x : ℂ) ρ) ∧
      ∀ t : ℝ, |t - x| < ρ → F t = f t := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℂ ℂ E := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have hq : q.radius = p.radius := by
    simp only [FormalMultilinearSeries.radius, q, ContinuousMultilinearMap.norm_mkPiRing,
      FormalMultilinearSeries.norm_apply_eq_norm_coef]
  obtain ⟨ρ, w401770, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have w192077 : (ρ : ENNReal) ≤ q.radius := hq ▸ hρr.le.trans hp.r_le
  have hqs := (q.hasFPowerSeriesOnBall (w401770.trans_le w192077)).mono w401770 w192077
  have w475158 : (0 : ℝ) < ρ := by exact_mod_cast w401770
  refine ⟨ρ, w475158, fun w => q.sum (w - x), ?_, ?_⟩
  · have hd := hqs.differentiableOn
    rw [Metric.eball_coe] at hd
    refine hd.comp ((differentiable_id.sub_const _).differentiableOn) fun w hw => ?_
    have h' := mem_ball_iff_norm.1 hw
    rw [mem_ball_zero_iff]
    exact h'
  · intro t ht
    have hmem : (t - x) ∈ Metric.eball (0 : ℝ) r := by
      refine lt_of_le_of_lt ?_ hρr
      rw [edist_zero_right]
      have : ‖t - x‖₊ ≤ ρ := by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]; exact ht.le
      exact_mod_cast this
    have h1 := hp.sum hmem
    rw [add_sub_cancel] at h1
    rw [h1]
    simp only [FormalMultilinearSeries.sum, q, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    congr 1
    ext n
    rw [← ofReal_sub, ← ofReal_pow, Complex.coe_smul]

private lemma w552727 {f : ℝ → E} (hf : ∀ x, AnalyticAt ℝ f x)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, ∃ F : ℂ → E, DifferentiableOn ℂ F (ball (θ : ℂ) ε) ∧
      ∀ t : ℝ, |t - θ| < ε → F t = f t := by
  choose ρ hρ F hF hFf using fun x => w605799 (hf x)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi))) (c := fun x => ball x (ρ x))
    (fun _ => isOpen_ball) (fun θ _ => mem_iUnion.2 ⟨θ, mem_ball_self (hρ θ)⟩)
  refine ⟨δ / 2, half_pos hδ, fun θ => ?_⟩
  set w930615 := toIcoMod Real.two_pi_pos 0 θ with w984714
  have hθ₀ : w930615 ∈ Icc 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  set n := toIcoDiv Real.two_pi_pos 0 θ
  set s : ℝ := n • (2 * Real.pi) with hs
  have hn : θ = w930615 + s := by
    have := self_sub_toIcoMod Real.two_pi_pos 0 θ
    rw [← w984714] at this
    linarith
  obtain ⟨y, hy⟩ := hcov w930615 hθ₀
  have key : |w930615 - y| + δ / 2 < ρ y := by
    rcases le_total y w930615 with h | h
    · have hm : w930615 + δ / 2 ∈ ball y (ρ y) := hy (by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith)
      rw [Real.ball_eq_Ioo] at hm
      rw [abs_of_nonneg (by linarith)]; linarith [hm.2]
    · have hm : w930615 - δ / 2 ∈ ball y (ρ y) := hy (by
        rw [Real.ball_eq_Ioo]; constructor <;> linarith)
      rw [Real.ball_eq_Ioo] at hm
      rw [abs_of_nonpos (by linarith)]; linarith [hm.1]
  refine ⟨fun w => F y (w - s), ?_, ?_⟩
  · refine (hF y).comp ((differentiable_id.sub_const _).differentiableOn) fun w hw => ?_
    rw [mem_ball_iff_norm] at hw ⊢
    have h1 : w - (s : ℂ) - y = (w - θ) + ((w930615 - y : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    rw [h1]
    calc ‖(w - θ) + ((w930615 - y : ℝ) : ℂ)‖ ≤ ‖w - θ‖ + ‖((w930615 - y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < δ / 2 + |w930615 - y| := by
        rw [norm_real, Real.norm_eq_abs]; linarith
      _ < ρ y := by linarith
  · intro t ht
    have h1 : |(t - s) - y| < ρ y := by
      have : (t - s) - y = (t - θ) + (w930615 - y) := by rw [hn]; ring
      rw [this]
      calc |(t - θ) + (w930615 - y)| ≤ |t - θ| + |w930615 - y| := abs_add_le _ _
        _ < ρ y := by linarith
    have h2 := hFf y (t - s) h1
    simp only [← ofReal_sub]
    rw [h2, hs, hper.sub_zsmul_eq]

private lemma w839937 {f : ℝ → E} (hf : ∀ x, AnalyticAt ℝ f x)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : ℂ → E, DifferentiableOn ℂ Φ {w : ℂ | |w.im| < ε} ∧
      (∀ t : ℝ, Φ t = f t) ∧ ∀ w₁ w₂ : ℂ, |w₁.im| < ε → |w₂.im| < ε →
        exp (I * w₁) = exp (I * w₂) → Φ w₁ = Φ w₂ := by
  obtain ⟨ε, hε, hex⟩ := w552727 hf hper
  choose F hF hFf using hex
  have w795422 : ∀ w : ℂ, ‖w - (w.re : ℂ)‖ = |w.im| := by
    intro w
    have : w - (w.re : ℂ) = (w.im : ℂ) * I := by apply Complex.ext <;> simp
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have w688553 : ∀ a b : ℝ, ‖(a : ℂ) - b‖ = |a - b| := by
    intro a b; rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  have hopen : IsOpen {w : ℂ | |w.im| < ε / 2} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  let Φ : ℂ → E := fun w => F w.re w
  have hdiff : DifferentiableOn ℂ Φ {w : ℂ | |w.im| < ε / 2} := by
    intro w₀ hw₀
    have w301194 : |w₀.im| < ε / 2 := hw₀
    set η := ε / 2 - |w₀.im| with hη
    have w458178 : 0 < η := by linarith
    have hloc : ∀ w ∈ ball w₀ η, Φ w = F w₀.re w := by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      have w588651 : |w.im| ≤ |w₀.im| + ‖w - w₀‖ := by
        have := abs_im_le_norm (w - w₀); rw [sub_im] at this
        calc |w.im| = |w₀.im + (w.im - w₀.im)| := by ring_nf
          _ ≤ |w₀.im| + |w.im - w₀.im| := abs_add_le _ _
          _ ≤ _ := by linarith
      have w999074 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        have := abs_re_le_norm (w - w₀); rwa [sub_re] at this
      let U := ball (w.re : ℂ) ε ∩ ball (w₀.re : ℂ) ε
      have w616946 : w ∈ U := by
        refine ⟨?_, ?_⟩ <;> rw [mem_ball_iff_norm]
        · rw [w795422]; linarith
        · calc ‖w - (w₀.re : ℂ)‖ = ‖(w - w₀) + (w₀ - (w₀.re : ℂ))‖ := by ring_nf
            _ ≤ ‖w - w₀‖ + ‖w₀ - (w₀.re : ℂ)‖ := norm_add_le _ _
            _ < ε := by rw [w795422]; linarith
      have hxU : (w.re : ℂ) ∈ U := by
        refine ⟨mem_ball_self hε, ?_⟩
        rw [mem_ball_iff_norm, w688553]; linarith [abs_nonneg w₀.im]
      refine w618516 (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter
        (convex_ball _ _)) hxU ((hF _).mono inter_subset_left) ((hF _).mono inter_subset_right)
        (fun t ht => ?_) w616946
      have h1 := ht.1; have h2 := ht.2
      rw [mem_ball_iff_norm, w688553] at h1 h2
      rw [hFf _ t h1, hFf _ t h2]
    have hd : DifferentiableAt ℂ (F w₀.re) w₀ :=
      (hF w₀.re).differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_iff_norm, w795422]; linarith))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self w458178)] with w hw using hloc w hw
  have w404472 : ∀ t : ℝ, Φ t = f t := by
    intro t
    simp only [Φ, ofReal_re]
    exact hFf t t (by simp [hε])
  have hshift : ∀ s : ℝ, (∀ t, f (t + s) = f t) → ∀ w : ℂ, |w.im| < ε / 2 →
      Φ (w + s) = Φ w := by
    intro s hs w hw
    have hsub : ball (w.re : ℂ) (ε / 2) ⊆ {w : ℂ | |w.im| < ε / 2} := by
      intro v w573381
      rw [mem_ball_iff_norm] at w573381
      have := abs_im_le_norm (v - (w.re : ℂ))
      simp only [sub_im, ofReal_im, sub_zero] at this
      show |v.im| < ε / 2
      linarith
    have w110546 : DifferentiableOn ℂ (fun v => Φ (v + s)) (ball (w.re : ℂ) (ε / 2)) := by
      refine hdiff.comp ((differentiable_id.add_const _).differentiableOn) fun v w573381 => ?_
      have h' : |v.im| < ε / 2 := hsub w573381
      show |(v + (s : ℂ)).im| < ε / 2
      simpa using h'
    refine w618516 isOpen_ball (convex_ball _ _) (mem_ball_self (by linarith)) w110546
      (hdiff.mono hsub) (fun t _ => ?_) (by rw [mem_ball_iff_norm, w795422]; exact hw)
    rw [← ofReal_add, w404472, w404472, hs]
  refine ⟨ε / 2, half_pos hε, Φ, hdiff, w404472, fun w₁ w₂ h₁ h₂ he => ?_⟩
  have h1 : exp (I * w₁ - I * w₂) = 1 := by rw [exp_sub, he, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
  have h3 : I * (w₁ - w₂ - n * (2 * Real.pi)) = 0 := by linear_combination hn
  have h4 : w₁ = w₂ + ((n * (2 * Real.pi) : ℝ) : ℂ) := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h I_ne_zero
    · push_cast; linear_combination h
  rw [h4, hshift _ (fun t => hper.int_mul n t) w₂ h₂]

theorem w192024 {H : ℂ → E}
    (hH : AnalyticOnNhd ℝ H (sphere (0 : ℂ) 1)) :
    ∃ r R : ℝ, r < 1 ∧ 1 < R ∧ ∃ G : ℂ → E,
      DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} ∧ EqOn G H (sphere 0 1) := by
  set f : ℝ → E := fun θ => H (exp (θ * I)) with w388461
  have hf : ∀ x, AnalyticAt ℝ f x := by
    intro x
    have w660186 : AnalyticAt ℝ (fun θ : ℝ => exp (θ * I)) x :=
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
        ((ofRealCLM.analyticAt x).mul analyticAt_const)
    exact (hH _ (by rw [mem_sphere_zero_iff_norm]; exact norm_exp_ofReal_mul_I x)).comp w660186
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp only [w388461]
    congr 1
    have : ((θ + 2 * Real.pi : ℝ) : ℂ) * I = θ * I + 2 * Real.pi * I := by push_cast; ring
    rw [this, exp_periodic]
  obtain ⟨ε, hε, Φ, hΦ, w279373, w076390⟩ := w839937 hf hper
  have hopen : IsOpen {w : ℂ | |w.im| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have w743437 : ∀ x : ℂ, I * (-I * x) = x := by
    intro x; rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have w237077 : ∀ z : ℂ, Real.exp (-ε) < ‖z‖ → ‖z‖ < Real.exp ε →
      |(-I * log z).im| < ε ∧ |(-I * log (-z) + Real.pi).im| < ε := by
    intro z h1 h2
    have hz : 0 < ‖z‖ := (Real.exp_pos _).trans h1
    have hl : |Real.log ‖z‖| < ε := abs_lt.2
      ⟨(Real.lt_log_iff_exp_lt hz).2 h1, (Real.log_lt_iff_lt_exp hz).2 h2⟩
    constructor
    · simpa [mul_im, log_re] using hl
    · simpa [mul_im, log_re] using hl
  refine ⟨Real.exp (-ε), Real.exp ε, (Real.exp_lt_exp.2 (neg_neg_of_pos hε)).trans_eq Real.exp_zero,
    Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.2 hε), fun z => Φ (-I * log z), ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := hz
    have w333658 : z ≠ 0 := by
      rintro rfl; simp only [norm_zero] at h1; exact absurd h1 (not_lt.2 (Real.exp_pos _).le)
    by_cases hs : z ∈ slitPlane
    · have hd : DifferentiableAt ℂ (fun z => Φ (-I * log z)) z :=
        (hΦ.differentiableAt (hopen.mem_nhds (w237077 z h1 h2).1)).comp z
          ((differentiableAt_log hs).const_mul _)
      exact hd.differentiableWithinAt
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        simp only [not_or, not_lt, ne_eq, not_not] at hs
        left
        have w795422 : z.re ≠ 0 := fun h => w333658 (Complex.ext h hs.2)
        simp only [neg_re]; exact neg_pos.2 (lt_of_le_of_ne hs.1 w795422)
      have hd : DifferentiableAt ℂ (fun z => Φ (-I * log (-z) + Real.pi)) z :=
        (hΦ.differentiableAt (hopen.mem_nhds (w237077 z h1 h2).2)).comp z
          ((((differentiableAt_log hs').comp z differentiable_neg.differentiableAt).const_mul _).add_const _)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      have hU : IsOpen {z : ℂ | Real.exp (-ε) < ‖z‖ ∧ ‖z‖ < Real.exp ε} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hU.mem_nhds ⟨h1, h2⟩] with y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; simp only [norm_zero] at hy; exact absurd hy.1 (not_lt.2 (Real.exp_pos _).le)
      refine w076390 _ _ (w237077 y hy.1 hy.2).1 (w237077 y hy.1 hy.2).2 ?_
      rw [w743437, exp_log hy0, mul_add, w743437, exp_add, exp_log (neg_ne_zero.2 hy0), mul_comm I,
        exp_pi_mul_I]
      ring
  · intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : -I * log z = (arg z : ℂ) := by
      apply Complex.ext <;> simp [mul_re, mul_im, log_re, log_im, hz]
    simp only
    rw [h1, w279373, w388461]
    simp only
    congr 1
    have := norm_mul_exp_arg_mul_I z
    rw [hz, ofReal_one, one_mul] at this
    exact this

end w439130.w772194.w438592.w813177.w925526
