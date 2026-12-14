import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w726277

variable {N n : ℕ}

private lemma w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w635371 (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w257996 {v : v506607 N} (w573381 : v ≠ 0) : w142498 v ≠ 0 := by
  intro h
  apply w573381
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498
  fun_prop

private lemma w135473 : Continuous (fun B : Fin (n + 1) → v506607 N => v376252 B) := by
  unfold v376252
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma w198985 (hF : w527779) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ)
    (hφ : v935088 φ) (X : ℂ → v506607 N) (hX : C.w374000 X) (c : ℂ) (hc : c ≠ 0) :
    C.v867252 δ φ (fun z => c • X z) = C.v867252 δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold w109341.v867252
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have w197245 : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [w197245, h]

private lemma w255376 (hC : w889430) (C : w109341 N n) (x : v506607 N) (X : ℂ → v506607 N)
    (hX : C.v732368 x X) : ∃ c : ℂ, c ≠ 0 ∧ C.v732368 x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have w966046 : X 0 ∈ C.w715738 := hdisc.2 0 (mem_ball_self one_pos)
  have w697155 : c0 ≠ 0 := by
    rintro rfl
    exact w966046.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ w697155, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero w697155, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact (((hC N n C.toCone).2.2 (X z) (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero w697155)).1
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have w197245 : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [w197245, w124187]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero w697155)))]

private lemma w953794 (X : ℂ → v506607 N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : w021741 (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have w223204 : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((w223204.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma w838757 {s : Set ℂ} (W : ℂ → v506607 N) (B : ℂ → Fin n → v506607 N)
    (hW : AnalyticOnNhd ℂ W s) (hB : AnalyticOnNhd ℂ B s) :
    AnalyticOnNhd ℂ (fun z => (Fin.cons (W z) (B z) : Fin (n + 1) → v506607 N)) s := by
  intro z hz
  rw [analyticAt_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero => simpa using hW z hz
  | succ j => simpa using analyticAt_pi_iff.1 (hB z hz) j

private lemma w528689 (hG : w915377) (C : Cone N n) (δ : ℝ) (ψ : v506607 N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → v506607 N) (B : ℂ → Fin (n + 1) → v506607 N) (s : Set ℂ)
    (hW : ContinuousOn W s) (hB : ContinuousOn B s) (hfr : ∀ z ∈ s, C.w012146 (W z) (B z)) :
    ContinuousOn (fun z => w102475 δ ψ (W z) (B z)) s := by
  have hpos : ∀ z ∈ s, v376252 (B z) ≠ 0 := fun z hz =>
    (((hG N (n + 1)).1 (B z)).2.1.2 (hfr z hz).2.2).ne'
  have w713276 : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hfr z hz).1.1
  unfold w102475
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((w135473.comp_continuousOn hB).log hpos)
  · exact continuousOn_const.mul
      ((w086785.comp_continuousOn hW).log fun z hz => w257996 (w713276 z hz))
  · exact hψ.comp hW fun z hz => w713276 z hz

theorem w690344 (hG : w915377) (hC : w889430) (hF : w527779)
    (hD : v702385) (hT : w431991) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (hφ : v935088 φ)
    (x : v506607 N) (hL : C.v741303 δ x) :
    ∃ A, ∀ X, C.v732368 x X → -A ≤ C.v867252 δ φ X := by
  obtain ⟨w160042, w671926⟩ := hL
  have w204204 := hF N n C δ φ hφ
  obtain ⟨w258809, w165211⟩ := w204204.2.1
  obtain ⟨w044916, w619306⟩ := hD N n C δ φ hφ
  refine ⟨w160042 + 2 * w258809, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := w255376 hC C x X hX
  rw [← w198985 hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → v506607 N := fun z => c • X z with w850221
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(w160042 + 2 * w258809) ≤ C.v867252 δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have w272961 := w953794 Y hX'.1.1 r hr
    have w135099 : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.w715738 := by
      intro z hz
      refine hX'.1.2 _ ?_
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toCone _ w272961 w135099
    obtain ⟨B, L, w768197⟩ := hT' r hr
    have w990265 : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← w990265] at w768197
    set W : ℂ → v506607 N := fun z => Y (↑(r * r) * z) with w591657
    set w439279 : ℂ → Fin (n + 1) → v506607 N := fun z => Fin.cons (W z) (B z) with w520885
    have w752705 : AnalyticOnNhd ℂ W (closedBall 0 1) := w768197.2.1.1
    have hBf : AnalyticOnNhd ℂ w439279 (closedBall 0 1) := w838757 W B w752705 w768197.2.2.1.1
    have w511102 : ∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (W z) (w439279 z) := fun z hz => (w768197.1 z hz).1
    have w547309 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have w800715 := w671926 W w439279 w752705 hBf w547309 w511102
    have hchar := w204204.2.2.2 W w439279 w752705 hBf w511102
    have w292249 : ContinuousOn W (closedBall 0 1) := w752705.continuousOn
    have hBc : ContinuousOn w439279 (closedBall 0 1) := hBf.continuousOn
    have hp0 : CircleIntegrable (fun z => w102475 δ 0 (W z) (w439279 z)) 0 1 :=
      ((w528689 hG C.toCone δ 0 continuousOn_const W w439279 _ w292249 hBc w511102).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have w713276 : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (w511102 z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp w292249 fun z hz => w713276 z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => w102475 δ φ (W z) (w439279 z)) = fun z => w102475 δ 0 (W z) (w439279 z) + φ (W z) := by
      funext z
      simp only [w102475, Pi.zero_apply, add_zero]
    have w018470 : w102475 δ φ (W 0) (w439279 0) = w102475 δ 0 (W 0) (w439279 0) + φ (W 0) := by
      simp only [w102475, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, w018470]
    have w401827 : -w258809 ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -w258809 = Real.circleAverage (fun _ => -w258809) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (w165211 (W z) (w511102 z (sphere_subset_closedBall hz)).1).1).1
    have w018247 : φ (W 0) ≤ w258809 := (abs_le.1 (w165211 (W 0) (w511102 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [w547309] at w018247 ⊢
    linarith
  have hE : 0 ≤ w075430 Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (w635371 _) (w635371 _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |w044916| * w075430 Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have w217079 : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have w463900 : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have w919484 := (w619306 x Y hX' (r * r) hs).2.2
  rw [w463900] at w919484
  have hk := key r ⟨hr0, hr1⟩
  have w791419 : w044916 * w075430 Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have w216465 : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 w919484).2
  linarith

end w439130.w772194.w726277
