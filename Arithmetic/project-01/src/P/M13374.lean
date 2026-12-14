import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.v795747

variable {N n : ℕ}

private lemma w635371 (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w225626 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : w646351 T f) (hT : T ≤ T') : w646351 T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

private lemma w862229 (C : Pair N n) {T T' : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (h : C.w362971 T X c L) (hT : T ≤ T') : C.w362971 T' X c L :=
  ⟨h.1, w225626 h.2.1 hT, w225626 h.2.2.1 hT, w225626 h.2.2.2 hT⟩

private lemma w034216 (C : Cone N n) {T T' : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (h : C.w369756 T X B L) (hT : T ≤ T') : C.w369756 T' X B L :=
  ⟨h.1, w225626 h.2.1 hT, w225626 h.2.2.1 hT, w225626 h.2.2.2 hT⟩

private lemma w987235 {f g : ℂ → v506607 N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma w128291 {f g : ℂ → v506607 N} (h : EqOn f g (ball 0 1)) : w075430 f = w075430 g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [w987235 h hz, h hz]

private lemma w280442 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) {f g : ℂ → v506607 N}
    (h : EqOn f g (ball 0 1)) : C.v867252 δ φ f = C.v867252 δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [w987235 h hz, h hz]

private lemma w183326 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (ε : ℝ) {f g : ℂ → v506607 N}
    (h : EqOn f g (ball 0 1)) : C.w464261 δ φ ε f = C.w464261 δ φ ε g := by
  unfold w109341.w464261
  rw [h (mem_ball_self one_pos), w987235 h (mem_ball_self one_pos),
    w280442 C δ φ h, w128291 h]

private lemma w982642 (C : w109341 N n) {x : v506607 N} {f g : ℂ → v506607 N}
    (h : EqOn f g (ball 0 1)) (hf : C.v732368 x f) : C.v732368 x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [w987235 h hz, h hz]

private lemma w304483 (y V : v506607 N) (c : ℂ) : w189011 y (c • V) = ‖c‖ ^ 2 * w189011 y V := by
  have h1 : w142498 (c • V) = ‖c‖ ^ 2 * w142498 V := by
    simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [w189011, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma w883519 {X : ℂ → v506607 N}
    (hi : IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, w142498 (deriv X z) / w142498 (X z) ≤ w075430 X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (w635371 _) (w635371 _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma w929931 (X : ℂ → v506607 N) : 0 ≤ w075430 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (w635371 _) (w635371 _)

private lemma w817983 (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem w178628 : w473353 := by
  intro _ w760459 w552327 w577631 w251088 w064394 w123472 N n C δ φ x D v hδ hsup hx hD hL hV
  have hinv : v935088 φ := hsup.1
  obtain ⟨A, hA⟩ := w123472 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := w552327 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, w356413, w934459, hchar⟩ :=
    w251088 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, w400201, hYX, w851706⟩ := w064394 N n C δ φ x ε X hinv hε w356413
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have w412194 : C.v732368 x Y := w982642 C hXY w356413.1
  have w676859 : w075430 Y = w075430 X := (w128291 hXY).symm
  have w523108 : C.v867252 δ φ Y = C.v867252 δ φ X := (w280442 C δ φ hXY).symm
  have w937673 : C.w464261 δ φ ε Y = C.w464261 δ φ ε X := (w183326 C δ φ ε hXY).symm
  obtain ⟨T₁, hT₁⟩ := w577631 N n C.toPair Y w400201 w851706
  obtain ⟨T₂, hT₂⟩ := w760459 N n C.toPair.toCone Y w400201 w851706
  obtain ⟨θ, hθ, w425588⟩ := hA (max T₁ T₂) ε hε (η / 3) hη₁
  obtain ⟨r, hr, w740289⟩ :=
    w817983 |w189011 (Y 0) (deriv Y 0)| (|b| * w075430 Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨c, L, w916902⟩ := hT₁ r hr
  obtain ⟨B, M, w332441⟩ := hT₂ r hr
  have w120066 := w862229 C.toPair w916902 (le_max_left T₁ T₂)
  have w483263 := w034216 C.toPair.toCone w332441 (le_max_right T₁ T₂)
  obtain ⟨hadm, w697885, w919484⟩ := hb x Y w412194 r hr
  have w076856 : 0 ≤ w075430 Y := w929931 Y
  have w939143 : w075430 (fun z => Y (r * z)) ≤ w075430 Y := by
    rw [w697885]
    exact w883519 w412194.2.2 hr.2.le
  have w073012 : 0 ≤ w075430 (fun z => Y (r * z)) := w929931 _
  have w463900 : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.v867252 δ φ Y - C.v867252 δ φ (fun z => Y (r * z))| ≤
      |b| * w075430 Y * (-Real.log r) :=
    w919484.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) w076856) w463900)
  have w197245 : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have w367731 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.w464261 δ φ ε (fun z => Y (r * z)) = r ^ 2 * w189011 (Y 0) (deriv Y 0) -
      C.v867252 δ φ (fun z => Y (r * z)) - ε * w075430 (fun z => Y (r * z)) := by
    simp only [w109341.w464261, w197245, w304483, w367731, mul_zero]
  have w101366 : C.w464261 δ φ ε Y = w189011 (Y 0) (deriv Y 0) - C.v867252 δ φ Y - ε * w075430 Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (w189011 (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (w189011 (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.v867252 δ φ Y - C.v867252 δ φ (fun z => Y (r * z)))
  have w009678 := le_abs_self (C.v867252 δ φ Y - C.v867252 δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left w939143 hε.le
  have hm1 := min_le_left θ (η / 3)
  have w304552 := min_le_right θ (η / 3)
  have w639603 := mul_nonneg (mul_nonneg (abs_nonneg b) w076856) w463900
  have w752278 : ∀ Z, C.v732368 x Z → C.w464261 δ φ ε Z ≤ C.w464261 δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z w512847
    have := w356413.2 Z w512847
    linarith
  have w401429 := w425588 x (fun z => Y (r * z)) c L B M v w120066 w483263 hadm hV w752278
  have hw : ε * (1 + w075430 (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [w676859] at w939143
    nlinarith
  have hA1 : A * (ε * (1 + w075430 (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + w075430 (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have w427030 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hAε : A * ε * (1 + w075430 (fun z => Y (r * z))) = A * (ε * (1 + w075430 (fun z => Y (r * z)))) := by ring
  linarith

end w439130.w772194.v795747
