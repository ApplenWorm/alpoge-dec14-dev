import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w285322.w542234

variable {N : ℕ}

theorem w741592 {X : ℂ → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem w724522 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem w373677 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem w973830 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem w280532 (v : v506607 N) : w142498 v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold w142498; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem w982883 (v : v506607 N) : (w142498 v : ℂ) = star v ⬝ᵥ v := by
  unfold w142498; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem w363806 {X : ℂ → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => w142498 (X t)) z := by
  simp only [w280532]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((w373677 (w741592 hX i)).pow 2).add ((w973830 (w741592 hX i)).pow 2)

theorem w217205 {X V : ℂ → v506607 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (w724522 (w741592 hX i)).mul (w741592 hV i)

theorem w584023 {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  unfold w142498
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact w573381 (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def w059248 (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem w059248.mul {f g : ℂ → ℂ} {z : ℂ} {Mf w646213 : ℝ} (hf : w059248 f z Mf) (hg : w059248 g z w646213) :
    w059248 (fun t => f t * g t) z (‖f z‖ * w646213 + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', w086941⟩ := hf
  obtain ⟨g', hg', w571971⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * w646213 + ‖g z‖ * Mf := by gcongr

theorem w059248.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : w059248 f z M) : w059248 (fun t => star (f t)) z M := by
  obtain ⟨f', hf', w086941⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) w086941) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem w059248.v078602 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, w059248 (f i) z (M i)) :
    w059248 (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' w086941 using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => w086941 i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem w059248.v308409 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : w059248 f z M) (h0 : f z ≠ 0) :
    w059248 (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', w086941⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) w086941) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem w059248.apply {X : ℂ → v506607 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    w059248 (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem w059248.w261088 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : w059248 f z M) : ‖v809484 f z 1‖ ≤ M ∧ ‖w117638 f z 1‖ ≤ M := by
  obtain ⟨f', hf', w086941⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using w086941)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using w086941)
  unfold v809484 w117638; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem w059248.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : w059248 f z M) (h : M ≤ M') : w059248 f z M' := by
  obtain ⟨f', hf', w086941⟩ := hf; exact ⟨f', hf', w086941.trans h⟩

theorem w612437 (v : v506607 N) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h0 : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := by gcongr
    _ = w142498 v := Real.sq_sqrt h0

theorem w059248.w493614 {X V : ℂ → v506607 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (w029736 : ‖X z‖ ≤ T) (w778637 : ‖V z‖ ≤ T) :
    w059248 (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (w059248.v078602 Finset.univ fun i _ => (w059248.apply hX i).conj.mul (w059248.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans w029736
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans w778637
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem w013308 (X V : ℂ → v506607 N) :
    (fun t => star (X t) ⬝ᵥ V t / (w142498 (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [w982883, div_eq_mul_inv]; rfl

theorem w059248.v904375 {X V : ℂ → v506607 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (w029736 : ‖X z‖ ≤ T) (w778637 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    w059248 (fun t => star (X t) ⬝ᵥ V t / (w142498 (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [w013308]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (w142498 (X z) : ℂ) := by rw [w982883]; rfl
  have hn : 1 / T ^ 2 ≤ w142498 (X z) := by
    refine le_trans ?_ (w612437 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < w142498 (X z) := lt_of_lt_of_le (by positivity) hn
  have w974173 : ‖∑ i, star (X z i) * X z i‖ = w142498 (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have w401770 : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at w974173; linarith
  have hu := w059248.w493614 hX hV w029736 w778637
  have hr := (w059248.w493614 hX hX w029736 w029736).v308409 w401770
  refine (hu.mul hr).mono ?_
  rw [w974173, norm_inv, w974173]
  have w916552 : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans w029736) ((norm_le_pi_norm (V z) i).trans w778637)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := w142498 (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have w575868 : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left w575868 (by positivity)
    exact mul_le_mul w916552 this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem w682477 {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem w261323 (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → v506607 N), w646351 T X → w646351 T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖v809484 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖w117638 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have w167635 : ∀ z ∈ ball (0 : ℂ) 1,
      ‖v809484 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖w117638 (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (w059248.v904375 ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).w261088
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((w682477 hX.1).add (w682477 hV.1)).const_mul _
  have w107972 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (w682477 hX.1) (w682477 hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) w107972
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (w167635 z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) w107972
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (w167635 z hz).2)


theorem w755150 {X V : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / w142498 (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => w189011 (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (w142498 (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := w584023 (w966046 z hz)
    exact (w217205 (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (w363806 (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := w584023 (w966046 z hz)
    have he : (fun t => w189011 (X t) (V t)) = fun t => (w142498 (X t) * w142498 (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / w142498 (X t) ^ 2 := by
      funext t; unfold w189011; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := w217205 (hX z hz) (hV z hz)
    exact (((w363806 (hX z hz)).mul (w363806 (hV z hz))).sub (((w373677 hd).pow 2).add ((w973830 hd).pow 2))).div
      ((w363806 (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => w142498 (X t)) (analyticAt_log (w584023 (w966046 z hz)))
      (w363806 (hX z hz))

end w439130.w772194.w285322.w542234
