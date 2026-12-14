import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.v795747

private lemma w124187 {k : ℕ} (c : ℂ) (V : v506607 k) : w142498 (c • V) = ‖c‖ ^ 2 * w142498 V := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w584610 {k : ℕ} (V : v506607 k) : 0 ≤ w142498 V :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma w522873 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : v506607 k) :
    w098123 H (c • V) = ‖c‖ ^ 2 * w098123 H V := by
  have h : star (c • V) ⬝ᵥ H.mulVec (c • V) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star V ⬝ᵥ H.mulVec V) := by
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  simp only [w098123, h, Complex.re_ofReal_mul]

private lemma w210143 {k : ℕ} {s : Set ℂ} {M : ℂ → Fin k → Fin k → ℂ} {V : ℂ → v506607 k}
    (hM : ContinuousOn M s) (hV : ContinuousOn V s) :
    ContinuousOn (fun z => w098123 (Matrix.of (M z)) (V z)) s := by
  have w743168 : ∀ i j, ContinuousOn (fun z => M z i j) s := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)
  have w021286 : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
  unfold w098123
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
    (continuous_star.comp_continuousOn (w021286 i)).mul
      (continuousOn_finsetSum _ fun j _ => (w743168 i j).mul (w021286 j)))

private lemma w286965 (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball (0 : ℂ) R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := Real.log)]
  simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.reduceSub, pow_one]
  exact (Real.continuous_mul_log.integrableOn_Icc (μ := volume) (a := 0) (b := R)).mono_set Ioo_subset_Icc_self

private lemma w926010 (F : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) 1, F (r * z) = (r ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, F w := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F (ball (0 : ℂ) 1) hr
  simp only [Complex.finrank_real_complex, smul_unitBall_of_pos hr, smul_eq_mul, Complex.real_smul] at h
  exact h

private lemma w774538 {F : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : IntegrableOn F (ball (0 : ℂ) r)) : IntegrableOn (fun z : ℂ => F (r * z)) (ball (0 : ℂ) 1) := by
  rw [← integrable_indicator_iff measurableSet_ball] at hF ⊢
  have h := (integrable_comp_smul_iff volume ((ball (0 : ℂ) r).indicator F) hr.ne').2 hF
  refine h.congr (Eventually.of_forall fun z => ?_)
  have hmem : r • z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have h' := hmem.2 hz
    rw [Complex.real_smul] at h'
    simp only [indicator_of_mem hz, indicator_of_mem h', Complex.real_smul]
  · simp only [indicator_of_notMem hz, indicator_of_notMem (mt hmem.1 hz)]

theorem w425285 : w890698 := by
  intro hG hF N n C δ φ hφ
  obtain ⟨⟨H, w069535, hH⟩, ⟨b, hb⟩, -, -⟩ := hF N n C δ φ hφ
  refine ⟨max b 0, fun x X hX r hr => ?_⟩
  obtain ⟨⟨hdiff, w557215⟩, ⟨c, hc⟩, hXint⟩ := hX
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have w045884 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hnr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr0]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hnr]
    nlinarith [norm_nonneg z]
  have hderiv : ∀ z, deriv (fun z => X (r * z)) z = (r : ℂ) • deriv X (r * z) := fun z =>
    deriv_comp_mul_left (r : ℂ) X z
  set f : ℂ → ℝ := fun z => w142498 (deriv X z) / w142498 (X z)
  set G : ℂ → ℝ := fun z => C.v489398 δ φ (X z) (deriv X z)
  have w029106 : ∀ z, 0 ≤ f z := fun z => div_nonneg (w584610 _) (w584610 _)
  have hfr : ∀ z, w142498 (deriv (fun z => X (r * z)) z) / w142498 (X (r * z)) = r ^ 2 * f (r * z) := by
    intro z
    rw [hderiv, w124187, hnr, mul_div_assoc]
  have w191334 : ContinuousOn (deriv X) (ball 0 1) :=
    (hdiff.contDiffOn (n := 1) isOpen_ball).continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have w767837 : ContinuousOn G (ball 0 1) := by
    have w674471 : ContinuousOn (fun z => H (X z)) (ball 0 1) := w069535.comp hdiff.continuousOn fun z hz => (w557215 z hz).1
    refine (w210143 w674471 w191334).congr fun z hz => ?_
    exact (hH (X z) (w557215 z hz).1).2 _
  have w799710 : ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ max b 0 * f z := by
    intro z hz
    have hy := (w557215 z hz).1
    obtain ⟨-, w169497, w699794, -⟩ := (hG N 0).2 (X z) hy.1 |>.2 (deriv X z)
    calc |G z| ≤ b * w189011 (X z) (deriv X z) := ((hb (X z) hy).2 (deriv X z)).1
      _ ≤ max b 0 * w189011 (X z) (deriv X z) := mul_le_mul_of_nonneg_right (le_max_left _ _) w169497
      _ ≤ max b 0 * f z := mul_le_mul_of_nonneg_left w699794 (le_max_right _ _)
  have w090789 : ∀ z ∈ ball (0 : ℂ) 1,
      C.v489398 δ φ (X (r * z)) (deriv (fun z => X (r * z)) z) = r ^ 2 * G (r * z) := by
    intro z hz
    have hy := (w557215 _ (hmaps z hz)).1
    rw [hderiv, (hH _ hy).2, w522873, hnr, ← (hH _ hy).2 (deriv X (r * z))]
  have w330732 : IntegrableOn G (ball 0 1) :=
    (Integrable.const_mul hXint (max b 0)).mono' (w767837.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
        rw [Real.norm_eq_abs]; exact w799710 z hz)
  have w463900 : ∀ R : ℝ, IntegrableOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖) (ball 0 R) := fun R =>
    Integrable.const_mul (Integrable.neg (w286965 R)) (2 / Real.pi)
  have w202028 : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 r) := by
    have h := IntegrableOn.continuousOn_mul_of_subset (w767837.mono (closedBall_subset_ball hr1))
      (w463900 r) (isCompact_closedBall 0 r) measurableSet_ball ball_subset_closedBall
    exact h.congr_fun (fun z _ => mul_comm _ _) measurableSet_ball
  have w418901 : Real.log r < 0 := Real.log_neg hr0 hr1
  set K := 2 / Real.pi * -Real.log r * max b 0 with hK
  have w454863 : MeasurableSet (ball (0 : ℂ) 1 \ ball 0 r) := measurableSet_ball.diff measurableSet_ball
  have w176468 : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, r ≤ ‖z‖ ∧ ‖z‖ < 1 := fun z hz =>
    ⟨by simpa [mem_ball_zero_iff] using hz.2, mem_ball_zero_iff.1 hz.1⟩
  have w598513 : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, |2 / Real.pi * -Real.log ‖z‖ * G z| ≤ K * f z := by
    intro z hz
    obtain ⟨hzr, w922698⟩ := w176468 z hz
    have w239942 : Real.log r ≤ Real.log ‖z‖ := Real.log_le_log hr0 hzr
    have w667311 : Real.log ‖z‖ < 0 := Real.log_neg (hr0.trans_le hzr) w922698
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi),
      abs_of_pos (by linarith : 0 < -Real.log ‖z‖)]
    calc 2 / Real.pi * -Real.log ‖z‖ * |G z| ≤ 2 / Real.pi * -Real.log r * (max b 0 * f z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (w799710 z hz.1)
            (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
      _ = K * f z := by rw [hK]; ring
  have w178664 : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
    have hcont : ContinuousOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
      refine (continuousOn_const.mul (ContinuousOn.neg ?_)).mul (w767837.mono sdiff_subset)
      exact continuous_norm.continuousOn.log fun z hz => (hr0.trans_le (w176468 z hz).1).ne'
    exact (Integrable.const_mul (hXint.mono_set sdiff_subset) K).mono' (hcont.aestronglyMeasurable w454863)
      (ae_restrict_of_forall_mem w454863 fun z hz => by rw [Real.norm_eq_abs]; exact w598513 z hz)
  have hsplit : ∀ g : ℂ → ℝ, IntegrableOn g (ball 0 r) → IntegrableOn g (ball 0 1 \ ball 0 r) →
      ∫ z in ball (0 : ℂ) 1, g z = (∫ z in ball (0 : ℂ) r, g z) + ∫ z in ball (0 : ℂ) 1 \ ball 0 r, g z := by
    intro g h1 h2
    rw [← setIntegral_union disjoint_sdiff_right w454863 h1 h2, union_sdiff_cancel hsub]
  have w793207 : IntegrableOn (fun z => 2 / Real.pi * Real.log r * G z) (ball 0 r) :=
    Integrable.const_mul (w330732.mono_set hsub) _
  have w111332 : C.v867252 δ φ (fun z => X (r * z)) = ∫ w in ball (0 : ℂ) r,
      (2 / Real.pi * -Real.log ‖w‖ * G w + 2 / Real.pi * Real.log r * G w) := by
    have e1 : C.v867252 δ φ (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) 1,
        r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * (r * z)‖ * G (r * z)) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      simp only [w090789 z hz, inv_mul_cancel_left₀ w045884]
      ring
    have e2 := w926010
      (fun w : ℂ => r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * w‖ * G w)) hr0
    rw [e1, e2, integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℂ)) 0)] with w hw _
    have hw0 : w ≠ 0 := hw
    rw [norm_mul, norm_inv, hnr, Real.log_mul (inv_ne_zero hr0.ne') (norm_ne_zero_iff.2 hw0), Real.log_inv]
    ring
  refine ⟨⟨⟨?_, fun z hz => w557215 _ (hmaps z hz)⟩, ⟨c, by simp [hc]⟩, ?_⟩, ?_, ?_⟩
  · exact hdiff.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn hmaps
  · have h : IntegrableOn (fun z : ℂ => r ^ 2 * f (r * z)) (ball 0 1) :=
      Integrable.const_mul (w774538 hr0 (hXint.mono_set hsub)) (r ^ 2)
    exact h.congr_fun (fun z _ => (hfr z).symm) measurableSet_ball
  · show ∫ z in ball (0 : ℂ) 1, w142498 (deriv (fun z => X (r * z)) z) / w142498 (X (r * z)) = ∫ z in ball (0 : ℂ) r, f z
    simp only [hfr]
    rw [integral_const_mul, w926010 f hr0, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  · have w785420 : C.v867252 δ φ X = ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ * G z := rfl
    have hE : w075430 X = ∫ z in ball (0 : ℂ) 1, f z := rfl
    rw [w785420, w111332, hsplit _ w202028 w178664, integral_add w202028 w793207, integral_const_mul, hE,
      hsplit f (hXint.mono_set hsub) (hXint.mono_set sdiff_subset)]
    have h1 : |∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z| ≤
        K * ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set sdiff_subset) K)
        (ae_restrict_of_forall_mem w454863 fun z hz => by rw [Real.norm_eq_abs]; exact w598513 z hz)
    have h2 : |∫ z in ball (0 : ℂ) r, G z| ≤ max b 0 * ∫ z in ball (0 : ℂ) r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set hsub) _)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
          rw [Real.norm_eq_abs]; exact w799710 z (hsub hz))
    have hp : 0 ≤ ∫ z in ball (0 : ℂ) r, f z := setIntegral_nonneg measurableSet_ball fun z _ => w029106 z
    have hq : 0 ≤ ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := setIntegral_nonneg w454863 fun z _ => w029106 z
    have hpi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hL : 0 ≤ 2 / Real.pi * -Real.log r := mul_nonneg (by positivity) (by linarith)
    have hB : 0 ≤ max b 0 := le_max_right _ _
    set p := ∫ z in ball (0 : ℂ) r, f z
    set q := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z
    set a := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z
    set g := ∫ z in ball (0 : ℂ) r, G z
    set u := ∫ z in ball (0 : ℂ) r, 2 / Real.pi * -Real.log ‖z‖ * G z
    calc |u + a - (u + 2 / Real.pi * Real.log r * g)| = |a + (2 / Real.pi * -Real.log r) * g| := by
          ring_nf
      _ ≤ |a| + (2 / Real.pi * -Real.log r) * |g| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg hL]
      _ ≤ K * q + (2 / Real.pi * -Real.log r) * (max b 0 * p) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hL)
      _ = 2 / Real.pi * (max b 0 * (p + q) * -Real.log r) := by rw [hK]; ring
      _ ≤ 1 * (max b 0 * (p + q) * -Real.log r) :=
          mul_le_mul_of_nonneg_right hpi (mul_nonneg (mul_nonneg hB (add_nonneg hp hq)) (by linarith))
      _ = max b 0 * (p + q) * -Real.log r := one_mul _

end w439130.w772194.v795747
