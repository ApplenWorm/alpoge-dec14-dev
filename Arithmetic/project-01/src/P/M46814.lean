import P.M99354
import P.M32394
set_option autoImplicit false

open Filter Topology w341306 w341306.w776185
open Matrix hiding vec
open scoped InnerProductSpace

namespace w675311.w776185

theorem w805104.v952775 {N D a P k τ c : ℝ} (w314287 : 0 < N) (w109557 : 0 ≤ D) (h : D ≤ N⁻¹ * (a * P))
    (q : a ^ 2 ≤ N ^ 2 + τ ^ 2 * k + c * N ^ 2) : D ^ 2 * Real.exp (-(k / N ^ 2) * τ ^ 2 - c) ≤ P ^ 2 := by
  have h1 : D ^ 2 ≤ (N⁻¹ * (a * P)) ^ 2 := pow_le_pow_left₀ w109557 h 2
  have h2 : a ^ 2 ≤ N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c) := by
    refine q.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg N)))
    field_simp
    ring
  have e : -(k / N ^ 2) * τ ^ 2 - c = -(k / N ^ 2 * τ ^ 2 + c) := by ring
  rw [e, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h1.trans ?_
  calc (N⁻¹ * (a * P)) ^ 2 = P ^ 2 / N ^ 2 * a ^ 2 := by field_simp
    _ ≤ P ^ 2 / N ^ 2 * (N ^ 2 * Real.exp (k / N ^ 2 * τ ^ 2 + c)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 w314287.ne')]

theorem w931612 : w804453 → w285585 → w415922 := by
  intro _ w398810 B _ _ _ n r O θ 𝓗 h s m x hx ne w
  obtain ⟨C, A, Y, C0, -, w590009, du, -, ho⟩ := h.frame _ m
  have w770535 : ∀ β : Fin r → ℂ, w142498 β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  have pos : 0 < ‖ev (x s)‖ := norm_pos_iff.2 fun e => ne (congrArg WithLp.ofLp e)
  have w464246 : AnalyticAt ℂ (fun t : ℂ => s + t • w) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have e0 : s + (0 : ℂ) • w = s := by rw [zero_smul, add_zero]
  have nm : ∀ z : ℂ, ‖(Matrix.of fun _ _ : Fin 1 => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * z).det‖ = ‖ev (x s)‖⁻¹ * ‖z‖ := fun z => by
    rw [det_fin_one, Matrix.of_apply, norm_mul, Complex.norm_real, norm_inv, norm_norm]
  refine w398810 1 (fun t => Matrix.of fun _ _ => ((‖ev (x s)‖⁻¹ : ℝ) : ℂ) * ⟪ev (Y (s + t • w) *ᵥ x s), ev (x (s + t • w))⟫_ℂ)
    _ 0 _ (C * ‖w‖ ^ 3) (fun a b => ?_) ?_ ?_ ?_
  · have ho' : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), DifferentiableAt ℂ (fun t => (Y t)ᴴ *ᵥ x t) t := by
      rw [e0]
      exact ho x hx
    exact analyticAt_const.mul ((w171972.w513605 w464246 ho' fun i => star (x s i)).congr (.of_forall fun t => (w171972.w857745 _ _ _).symm))
  · show 0 < w142498 (x (s + (0 : ℂ) • w))
    rw [e0, w770535]
    positivity
  · show _ = w142498 (x (s + (0 : ℂ) • w))
    rw [nm, e0, w590009, one_mulVec, w770535, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
    field_simp
  · have w069959 : ∀ᶠ t in 𝓝 (s + (0 : ℂ) • w), w101243 (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3) := by
      rw [e0]
      exact du
    filter_upwards [w464246.continuousAt.eventually w069959] with t d
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)), ?_⟩
    have q := d.2.2 (x s)
    have u : w142498 (θ s (s + t • w - s) *ᵥ x s) = ‖t‖ ^ 2 * w142498 (θ s w *ᵥ x s) := by
      rw [add_sub_cancel_left, map_smul, smul_mulVec, w770535, w770535, ← mul_pow, ← norm_smul]
      rfl
    rw [u, add_sub_cancel_left, norm_smul, w770535 (x s), w770535 (Y _ *ᵥ _), w770535 (_ᴴ *ᵥ _)] at q
    rw [nm, w770535 (x s), w770535 (x (s + t • w)), sub_zero]
    refine w805104.v952775 pos (by positivity) (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)) ?_
    nlinarith [sq_nonneg ‖ev ((θ s (t • w))ᴴ *ᵥ x s)‖]

end w675311.w776185
