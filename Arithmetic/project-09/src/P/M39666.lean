import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w055871

open w439130.w772194

variable {N n : ℕ}

private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma w584610 (y : v506607 N) : 0 ≤ w142498 y :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖y i‖

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma w570516 {p : MvPolynomial (Fin N) ℂ} (hp : ∃ e, p.IsHomogeneous e) {y : v506607 N}
    (hy : MvPolynomial.eval y p = 0) (c : ℂ) : MvPolynomial.eval (c • y) p = 0 := by
  obtain ⟨e, he⟩ := hp
  have key : MvPolynomial.eval (c • y) p = c ^ e * MvPolynomial.eval y p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsum : ∑ i ∈ d.support, d i = e := (he.degree_eq_sum_deg_support hd).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    ring
  rw [key, hy, mul_zero]

theorem w225626 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : w646351 T f) (hT : T ≤ T') : w646351 T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem w034216 {C : Cone N n} {T T' : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (h : C.w369756 T X B L) (hT : T ≤ T') : C.w369756 T' X B L :=
  ⟨h.1, w225626 h.2.1 hT, w225626 h.2.2.1 hT, w225626 h.2.2.2 hT⟩

theorem w225794 {C : Cone N n} {ρ T T' : ℝ} {X V : ℂ → v506607 N} {Y : ℂ → ℂ → v506607 N}
    (h : C.w505523 ρ T X V Y) (hT : T ≤ T') : C.w505523 ρ T' X V Y := by
  obtain ⟨h1, W, R, hW, hR⟩ := h
  exact ⟨h1, W, R, w225626 hW hT, fun t ht => ⟨w225626 (hR t ht).1 hT, (hR t ht).2⟩⟩

theorem w189534 {C : Cone N n} {T : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (h : C.w369756 T X B L) : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ (N * T) * ‖X z‖ := by
  intro z hz
  obtain ⟨hfr, -, -, hL⟩ := h
  have h1 := (hfr z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h1
  have w917961 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (hL.2.1 z hz)
  have hT : 0 ≤ T := (norm_nonneg _).trans w917961
  calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by rw [h1]; simp
    _ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul ((norm_le_pi_norm _ i).trans w917961) (norm_le_pi_norm _ i) (norm_nonneg _) hT
    _ = (N * T) * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem w993331 (X : ℂ → v506607 N) : 0 ≤ w075430 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (w584610 _) (w584610 _)

theorem w468191 {T : ℝ} {b : ℂ → Fin n → v506607 N} (hb : w646351 T b) (j : Fin n) :
    w646351 (3 * |T| + 2 * T ^ 2 * (volume (ball (0 : ℂ) 1)).toReal) (fun z => z • b z j) ∧
      deriv (fun z => z • b z j) 0 = b 0 j := by
  have hbj : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun z => b z j) z := fun z hz =>
    analyticAt_pi_iff.1 (hb.1 z hz) j
  have hV : AnalyticOnNhd ℂ (fun z => z • b z j) (closedBall 0 1) := fun z hz => analyticAt_id.smul (hbj z hz)
  have hd : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (fun z => z • b z j) w = w • deriv (fun z => b z j) w + b w j :=
    fun w hw => by
      have h : HasDerivAt (fun z => z • b z j) (w • deriv (fun z => b z j) w + (1 : ℂ) • b w j) w :=
        (hasDerivAt_id' w).smul (hbj w hw).differentiableAt.hasDerivAt
      rw [h.deriv]
      simp
  have hvol : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  have hT : ∀ w ∈ closedBall (0 : ℂ) 1, ‖b w j‖ ≤ |T| := fun w hw =>
    ((norm_le_pi_norm (b w) j).trans (hb.2.1 w hw)).trans (le_abs_self T)
  refine ⟨⟨hV, fun z hz => ?_, ?_⟩, ?_⟩
  · rw [norm_smul]
    have w922698 : ‖z‖ ≤ 1 := by simpa using hz
    have := hT z hz
    nlinarith [norm_nonneg z, norm_nonneg (b z j), abs_nonneg T, sq_nonneg T]
  · have w167635 : ∀ w ∈ ball (0 : ℂ) 1,
        ‖deriv (fun z => z • b z j) w‖ ^ 2 ≤ 2 * T ^ 2 + 2 * ‖deriv b w‖ ^ 2 := fun w hw => by
      have hw' := ball_subset_closedBall hw
      have w197245 : deriv (fun z => b z j) w = deriv b w j :=
        (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) j).symm
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw'
      have h1 : ‖deriv (fun z => z • b z j) w‖ ≤ |T| + ‖deriv b w‖ := by
        rw [hd w hw', w197245]
        calc ‖w • deriv b w j + b w j‖ ≤ ‖w‖ * ‖deriv b w j‖ + ‖b w j‖ := by
              rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ 1 * ‖deriv b w‖ + |T| := by
              gcongr
              · exact norm_le_pi_norm _ j
              · exact hT w hw'
          _ = |T| + ‖deriv b w‖ := by ring
      have h2 : |T| ^ 2 = T ^ 2 := sq_abs T
      nlinarith [norm_nonneg (deriv (fun z => z • b z j) w), norm_nonneg (deriv b w), abs_nonneg T,
        sq_nonneg (|T| - ‖deriv b w‖)]
    have hi1 : IntegrableOn (fun w => ‖deriv (fun z => z • b z j) w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hV.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have w264240 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hc : IntegrableOn (fun _ : ℂ => 2 * T ^ 2) (ball (0 : ℂ) 1) := integrableOn_const measure_ball_lt_top.ne
    have hmono := setIntegral_mono_on hi1 (hc.add (w264240.const_mul 2)) measurableSet_ball w167635
    simp only [Pi.add_apply] at hmono
    rw [integral_add hc (w264240.const_mul 2), setIntegral_const,
      integral_const_mul] at hmono
    have w688553 : volume.real (ball (0 : ℂ) 1) = (volume (ball (0 : ℂ) 1)).toReal := rfl
    rw [w688553, smul_eq_mul] at hmono
    have := hb.2.2
    nlinarith [le_abs_self T, abs_nonneg T]
  · rw [hd 0 (by simp)]
    simp

theorem w018703 {C : Cone N n} {ρ T : ℝ} {X V : ℂ → v506607 N} {Y : ℂ → ℂ → v506607 N}
    (hY : C.w505523 ρ T X V Y) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    AnalyticOnNhd ℂ (Y t) (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Y t z ∈ C.w715738) ∧ Y t 0 = X 0 ∧
      deriv (Y t) 0 = deriv X 0 + t • deriv V 0 := by
  obtain ⟨h1, W, R, -, hR⟩ := hY
  refine ⟨fun z hz => ?_, fun z hz => (h1 t ht z hz).2, (hR t ht).2.2.1, (hR t ht).2.2.2⟩
  have := (h1 t ht z hz).1.comp (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : ℂ => (t, w)) z)
  exact this

theorem w266769 (w819823 : w527779) (w501723 : w915377) (C : w109341 N n) {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {Y : ℂ → v506607 N} {e : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y (closedBall 0 1))
    (he : AnalyticOnNhd ℂ e (closedBall 0 1)) (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0)
    (w299347 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.w715738) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.v732368 x (fun z => e z • Y z)) ∧
    C.v867252 δ φ (fun z => e z • Y z) = C.v867252 δ φ Y ∧
    w189011 (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = w189011 (Y 0) (deriv Y 0) := by
  have w512847 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.w715738 := fun z hz =>
    ⟨smul_ne_zero (he0 z hz) (w299347 z hz).1, fun j => w570516 (C.homogeneous j) ((w299347 z hz).2 j) _⟩
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (w512847 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      fun z hz => hZC z (ball_subset_closedBall hz)⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => w142498 (deriv (fun z => e z • Y z) z) / w142498 (e z • Y z)) (closedBall 0 1) :=
      (w086785.comp_continuousOn w512847.deriv.continuousOn).div
        (w086785.comp_continuousOn w512847.continuousOn) fun z hz => (w584023 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (w819823 N n C δ φ hφ).2.1
    unfold w109341.v867252
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (w299347 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((w501723 N 0).2 (Y 0) (w299347 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

end w439130.w772194.w055871
