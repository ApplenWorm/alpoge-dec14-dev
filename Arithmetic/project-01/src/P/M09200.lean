import P.M29184

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w772194.w848706

open w439130.w772194

variable {E : Type} [NormedAddCommGroup E]

private lemma v983619 {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ M, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩

private lemma w338556 [NormedSpace ℂ E] [CompleteSpace E] {h : ℂ → E} {b : ℂ → ℝ} (hb : IntegrableOn b (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ^ 2 ≤ b z) :
    IntegrableOn (fun z => ‖deriv h z‖ ^ 2) (ball 0 1) := by
  refine Integrable.mono' hb (((aestronglyMeasurable_deriv h _).norm).pow 2) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hle z hz

private lemma w246236 [NormedSpace ℂ E] {f : ℂ → E} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ f z :=
  hf.differentiableAt (isOpen_ball.mem_nhds hz)

theorem w264264 [NormedSpace ℂ E] (c : E) : w021741 (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const _, ?_⟩
  simp

theorem w278686 [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine w338556 ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  rw [Pi.add_apply]
  rw [deriv_fun_add (w246236 hf.2.1 hz) (w246236 hg.2.1 hz)]
  have h1 := norm_add_le (deriv f z) (deriv g z)
  have h2 := norm_nonneg (deriv f z + deriv g z)
  nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

theorem w231250 [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine w338556 ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  rw [Pi.add_apply]
  rw [deriv_fun_sub (w246236 hf.2.1 hz) (w246236 hg.2.1 hz)]
  have h1 := norm_sub_le (deriv f z) (deriv g z)
  have h2 := norm_nonneg (deriv f z - deriv g z)
  nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

theorem w385024 {f g : ℂ → ℂ} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z * g z) := by
  obtain ⟨Mf, w320442, hMf⟩ := v983619 hf.1
  obtain ⟨w646213, w916139, hMg⟩ := v983619 hg.1
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, ?_⟩
  refine w338556
    ((hf.2.2.const_mul (2 * w646213 ^ 2)).add (hg.2.2.const_mul (2 * Mf ^ 2))) fun z hz => ?_
  show _ ≤ 2 * w646213 ^ 2 * _ + 2 * Mf ^ 2 * _
  rw [deriv_fun_mul (w246236 hf.2.1 hz) (w246236 hg.2.1 hz)]
  have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hA : ‖deriv f z * g z‖ ≤ ‖deriv f z‖ * w646213 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMg z hz') (norm_nonneg _)
  have hB : ‖f z * deriv g z‖ ≤ Mf * ‖deriv g z‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMf z hz') (norm_nonneg _)
  have h1 := norm_add_le (deriv f z * g z) (f z * deriv g z)
  have h2 := norm_nonneg (deriv f z * g z + f z * deriv g z)
  have h3 : ‖deriv f z * g z + f z * deriv g z‖ ≤ ‖deriv f z‖ * w646213 + Mf * ‖deriv g z‖ := by linarith
  have h4 : 0 ≤ ‖deriv f z‖ * w646213 := mul_nonneg (norm_nonneg _) w916139
  have h5 : 0 ≤ Mf * ‖deriv g z‖ := mul_nonneg w320442 (norm_nonneg _)
  calc ‖deriv f z * g z + f z * deriv g z‖ ^ 2 ≤ (‖deriv f z‖ * w646213 + Mf * ‖deriv g z‖) ^ 2 :=
        pow_le_pow_left₀ h2 h3 2
    _ ≤ 2 * w646213 ^ 2 * ‖deriv f z‖ ^ 2 + 2 * Mf ^ 2 * ‖deriv g z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖deriv f z‖ * w646213 - Mf * ‖deriv g z‖)]

theorem w488618 [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} [Fintype ι] {f : ℂ → ι → E} (hf : w021741 f) (i : ι) :
    w021741 (fun z => f z i) := by
  refine ⟨(continuous_apply i).comp_continuousOn hf.1, differentiableOn_pi.1 hf.2.1 i, ?_⟩
  refine w338556 hf.2.2 fun z hz => ?_
  have hd := (w246236 hf.2.1 hz).hasDerivAt
  rw [(hasDerivAt_pi.1 hd i).deriv]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2

theorem w771559 [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} [Fintype ι] {f : ℂ → ι → E} (hf : ∀ i, w021741 (fun z => f z i)) : w021741 f := by
  refine ⟨continuousOn_pi.2 fun i => (hf i).1, differentiableOn_pi.2 fun i => (hf i).2.1, ?_⟩
  refine w338556
    ((integrable_finsetSum Finset.univ fun i _ => (hf i).2.2).const_mul (Fintype.card ι)) fun z hz => ?_
  have hd : HasDerivAt f (fun i => deriv (fun z => f z i) z) z :=
    hasDerivAt_pi.2 fun i => (w246236 (hf i).2.1 hz).hasDerivAt
  rw [hd.deriv]
  set x : ι → E := fun i => deriv (fun z => f z i) z
  have hsum : ‖x‖ ≤ ∑ i, ‖x i‖ :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2
      fun i => Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖x‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ (Finset.univ : Finset ι).card * ∑ i, ‖x i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (Fintype.card ι : ℝ) * ∑ i, ‖deriv (fun z => f z i) z‖ ^ 2 := by
        rw [Finset.card_univ]

theorem w080245 [NormedSpace ℂ E] [CompleteSpace E] {ι : Type} (s : Finset ι) {f : ι → ℂ → E} (hf : ∀ i ∈ s, w021741 (f i)) :
    w021741 (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w264264 (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact w278686 (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem w373763 {N : ℕ} {X : ℂ → v506607 N} (hX : w021741 X) (p : MvPolynomial (Fin N) ℂ) :
    w021741 (fun z => MvPolynomial.eval (X z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using w264264 a
  | add p q hp hq => simpa using w278686 hp hq
  | mul_X p i hp => simpa using w385024 hp (w488618 hX i)

theorem w225626 [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E} (h : w646351 T f) (hT : T ≤ T') : w646351 T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem w201360 [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : w021741 f) :
    ∃ T, ∀ r ∈ Set.Ioo (0 : ℝ) 1, w646351 T (fun z => f (r * z)) := by
  obtain ⟨M, w646646, hM⟩ := v983619 hf.1
  set D := ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
  refine ⟨max M D, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · intro z hz
    have hmem : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      exact (mul_le_of_le_one_right hr.1.le this).trans_lt hr.2
    exact (hf.2.1.analyticAt (isOpen_ball.mem_nhds hmem)).comp (analyticAt_const.mul analyticAt_id)
  · intro z hz
    have hmem : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      exact (mul_le_of_le_one_right hr.1.le this).trans hr.2.le
    exact (hM _ hmem).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hderiv : ∀ z : ℂ, ‖deriv (fun z => f (r * z)) z‖ ^ 2 = r ^ 2 * ‖deriv f (r • z)‖ ^ 2 := by
      intro z
      rw [show (fun z => f (r * z)) = (f <| (r : ℂ) * ·) from rfl, deriv_comp_mul_left, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, Complex.real_smul]
      ring
    simp_rw [hderiv]
    rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (fun w => ‖deriv f w‖ ^ 2) (ball (0 : ℂ) 1) hr.1, smul_unitBall_of_pos hr.1,
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.1.ne'), one_mul]
    refine setIntegral_mono_set hf.2.2 (Eventually.of_forall fun z => by positivity)
      (ball_subset_ball hr.2.le).eventuallyLE

end w439130.w772194.w848706
