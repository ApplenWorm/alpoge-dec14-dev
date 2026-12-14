import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w602534

open w439130.w772194

variable {N n : ℕ}

private lemma w780813 (z : ℂ) : w292380 (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold w292380
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem w473157 (w713519 : w010338) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := w713519.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [w780813, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma w929053 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y V : v506607 N) :
    C.v489398 δ φ y V - C.v489398 0 φ y V = δ * (w098123 (Matrix.of (C.w290733 y)) V + w189011 y V) := by
  unfold w109341.v489398
  ring

private lemma w472738 : Continuous fun p : (Fin N → Fin N → ℂ) × v506607 N => w098123 (Matrix.of p.1) p.2 := by
  simp only [w098123, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma w859051 (w819823 : w527779) (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    ContinuousOn (fun z => C.v489398 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, w069535, w471291⟩ := (w819823 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := w069535.comp hX.continuousOn hXC
  refine (w472738.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((w471291 (X z) (hXC z hz)).2 (deriv X z))

private lemma w820344 (w819823 : w527779) (w713519 : w010338) (C : w109341 N n) (δ : ℝ)
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.v489398 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := w859051 w819823 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (w473157 w713519).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem w918139 (w819823 : w527779) (w501723 : w915377) (w713519 : w010338) (C : w109341 N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : v506607 N → ℝ} (hφ : v935088 φ) {X : ℂ → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    C.v867252 0 φ X ≤ C.v867252 δ φ X := by
  unfold w109341.v867252
  refine setIntegral_mono_on (w820344 w819823 w713519 C 0 hφ hX hXC)
    (w820344 w819823 w713519 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have w463900 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ w098123 (Matrix.of (C.w290733 (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.w228863.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ w189011 (X z) (deriv X z) := (((w501723 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := w929053 C δ φ (X z) (deriv X z)
  have h2 : C.v489398 0 φ (X z) (deriv X z) ≤ C.v489398 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem w338817 (w819823 : w527779) (C : w109341 N n) {φ : v506607 N → ℝ} (hφ : v935088 φ)
    {X : ℂ → v506607 N} {b : ℂ → Fin n → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.w012146 (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ v376252 (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N)) :
    -Real.log (v376252 (Fin.cons (X 0) (b 0) : Fin (n + 1) → v506607 N)) + (n + 1) * Real.log (w142498 (X 0)) ≤
      φ (X 0) + C.v867252 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (w819823 N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ w102475 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < v376252 (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (v376252 (Fin.cons (X z) (b z) : Fin (n + 1) → v506607 N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [w102475, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [w102475, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end w439130.w772194.w602534
