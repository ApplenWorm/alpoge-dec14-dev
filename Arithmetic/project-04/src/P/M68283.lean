import Mathlib

noncomputable section

open MeasureTheory Metric Set Complex

namespace w439130.w772194.w438592.w316825.w636448

private lemma w309052 {n : ℕ} (y : Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : Fin n → ℝ) :
    torusMap y (fun _ => R) θ ∈ closedBall y R := by
  rw [mem_closedBall, dist_pi_le_iff hR]
  intro j
  simp [torusMap, norm_exp_ofReal_mul_I, abs_of_nonneg hR]

private lemma w924882 {n : ℕ} {y z : Fin n → ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ ball y R) (θ : Fin n → ℝ) (j : Fin n) : torusMap y (fun _ => R) θ j - z j ≠ 0 := by
  rw [mem_ball, dist_pi_lt_iff hR] at hz
  intro h
  have h1 : torusMap y (fun _ => R) θ j = z j := sub_eq_zero.1 h
  have h2 := hz j
  rw [← h1, dist_eq] at h2
  simp [torusMap, norm_exp_ofReal_mul_I, abs_of_pos hR] at h2

private lemma w953496 {n : ℕ} {f : (Fin n → ℂ) → ℂ} {y z : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (closedBall y R)) (hz : z ∈ ball y R) :
    TorusIntegrable (fun ζ => (∏ j, (ζ j - z j)⁻¹) * f ζ) y (fun _ => R) := by
  unfold TorusIntegrable
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply Continuous.continuousOn
  have w428092 : Continuous (torusMap y fun _ => R) := by
    unfold torusMap; fun_prop
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun j _ => ?_
    refine Continuous.inv₀ ?_ fun θ => w924882 hR hz θ j
    exact ((continuous_apply j).comp w428092).sub continuous_const
  · exact hf.comp_continuous w428092 fun θ => w309052 y hR.le θ

theorem w005787 {n : ℕ} {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall y R)) {z : Fin n → ℂ} (hz : z ∈ ball y R) :
    f z = ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
      torusIntegral (fun ζ => (∏ j, (ζ j - z j)⁻¹) * f ζ) y (fun _ => R) := by
  induction n with
  | zero =>
    rw [torusIntegral_dim0]
    simp [Subsingleton.elim z y]
  | succ n ih =>
    have hz' := hz
    rw [mem_ball, dist_pi_lt_iff hR] at hz'
    have htail : Fin.tail z ∈ ball (Fin.tail y) R := by
      rw [mem_ball, dist_pi_lt_iff hR]
      exact fun j => hz' j.succ
    have hcons : ∀ a w, a ∈ closedBall (y 0) R → w ∈ closedBall (Fin.tail y) R →
        (Fin.cons a w : Fin (n + 1) → ℂ) ∈ closedBall y R := by
      intro a w ha hw
      rw [mem_closedBall, dist_pi_le_iff hR.le] at hw ⊢
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ha
      · simpa [Fin.tail] using hw i
    have hg : DifferentiableOn ℂ (fun a => f (Fin.cons a (Fin.tail z))) (closedBall (y 0) R) := by
      refine hf.comp (by fun_prop) fun a ha => hcons a _ ha (ball_subset_closedBall htail)
    have h1 := hg.circleIntegral_sub_inv_smul (mem_ball.2 (by simpa using hz' 0))
    simp only [Fin.cons_self_tail, smul_eq_mul] at h1
    have h2 : ∀ a ∈ sphere (y 0) R, f (Fin.cons a (Fin.tail z)) = ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
        torusIntegral (fun w => (∏ j, (w j - Fin.tail z j)⁻¹) * f (Fin.cons a w)) (Fin.tail y)
          (fun _ => R) := by
      intro a ha
      refine ih (f := fun w => f (Fin.cons a w)) ?_ htail
      exact hf.comp (by fun_prop) fun w hw => hcons a w (sphere_subset_closedBall ha) hw
    have hint := w953496 hR hf.continuousOn hz
    rw [torusIntegral_succ hint]
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h3 : (∮ a in C(y 0, R), (a - z 0)⁻¹ * f (Fin.cons a (Fin.tail z))) =
        ∮ a in C(y 0, R), ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
          torusIntegral (fun w => (∏ j : Fin (n + 1), ((Fin.cons a w : Fin (n + 1) → ℂ) j - z j)⁻¹) *
            f (Fin.cons a w)) (y ∘ Fin.succ) ((fun _ => R) ∘ Fin.succ) := by
      refine circleIntegral.integral_congr hR.le fun a ha => ?_
      rw [h2 a ha, ← mul_assoc, mul_comm (a - z 0)⁻¹, mul_assoc, ← torusIntegral_const_mul]
      congr 2
      funext w
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring
    rw [circleIntegral.integral_const_mul] at h3
    rw [h3] at h1
    rw [pow_succ, mul_inv, mul_comm ((2 * Real.pi * I : ℂ) ^ n)⁻¹, mul_assoc, h1,
      inv_mul_cancel_left₀ hpi]

end w439130.w772194.w438592.w316825.w636448
