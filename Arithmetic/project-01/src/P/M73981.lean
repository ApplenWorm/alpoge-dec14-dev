import P.M94968

open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

theorem w534748.v044035 (w067924 : ∀ {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ}, ‖v821038 N‖ = 1 → ‖v821038 R‖ ≤ b * ‖s‖ ^ 2 →
      ‖v821038 (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖v821038 (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖v821038 ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2)
    (w161593 : w211864) (gp : w804453) (w553964 : w590948) (w398810 : w285585) (gc : w839393) : w223993 := by
  intro B _ _ _ n r O θ 𝓗 hg p Φ ξ t₀ w079063 m w397484 w586492
  obtain ⟨y, on, sp, e0⟩ := (gp _ p _).2.2.2.2.2 w586492
  have k : ∀ a, ∃ v, v821038 (θ (Φ t₀) v) = y a := fun a => by
    have : Submodule.span ℂ (Set.range y) ≤ LinearMap.range (v821038 ∘ₗ θ (Φ t₀)) := sp.trans_le (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩))
    exact this (Submodule.subset_span ⟨a, rfl⟩)
  choose v w573381 using k
  obtain rfl : y = fun a => v821038 (θ (Φ t₀) (v a)) := funext fun a => (w573381 a).symm
  suffices h : ∀ κ ≤ ∑ a, ‖v821038 ((θ (Φ t₀) (deriv Φ t₀))ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) (deriv Φ t₀))ᴴ)‖ ^ 2,
      v788731 (fun t => w923969 fun a => v821038 (θ (Φ t) (ξ a t))) t₀ κ by
    refine ⟨h 0 (Finset.sum_nonneg fun _ _ => sq_nonneg _), fun q => h _ ?_⟩
    obtain ⟨N, a, b, c⟩ := hg.w779923 _ m
    refine gc n r p N _ _ a b (c _) on ?_
    have := Submodule.apply_mem_span_image_of_mem_span v821038 q
    rwa [← Set.range_comp, Function.comp_def, ← sp] at this
  intro κ hκ
  obtain ⟨C, A, Y, C0, A1, w590009, du, ho, -⟩ := hg.frame _ m
  obtain ⟨C₀, w109557, h₀⟩ := w079063.choose_spec.has_fpower_series_dslope_fslope.analyticAt.differentiableAt.isBigO_sub.exists_nonneg
  rw [dslope_same] at h₀
  generalize deriv Φ t₀ = η at hκ h₀
  obtain ⟨c, c0, hc⟩ : ∃ c ≥ (0 : ℝ), ∀ w, ‖v821038 (θ (Φ t₀) w)‖ ≤ c * ‖w‖ := ⟨_, norm_nonneg _, (v821038 ∘ₗ θ (Φ t₀)).toContinuousLinearMap.le_opNorm⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ + ‖η‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * C₀) * ‖v821038 ((θ (Φ t₀) η)ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have w828684 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M : ℝ, ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < 1 := fun M =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const one_pos
  refine w398810 p (fun t => Matrix.of fun a b => ⟪v821038 (θ (Φ t₀) (v a)), v821038 ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t))⟫_ℂ) _ t₀ κ
    (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) (fun a b => ?_) w586492 (by simpa only [A1, w590009, conjTranspose_one, one_mul, mul_one] using e0) ?_
  · let e := Module.finBasis ℂ B
    have z : ∀ i j, AnalyticAt ℂ (fun t => ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j) t₀ := fun i j => by
      have q : ∀ t, ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j = ∑ l, e.coord l (ξ b t) * ((Y (Φ t))ᴴ * θ (Φ t) (e l) * A (Φ t)) i j := fun t => by
        conv_lhs => rw [← e.sum_repr (ξ b t)]
        simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Module.Basis.coord_apply]
      simp only [q]
      refine Finset.analyticAt_fun_sum _ fun l _ => (((e.coord l).toContinuousLinearMap.analyticAt _).comp (w397484 b)).mul ?_
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [w079063.continuousAt.eventually (ho (e l) i j), w079063.eventually_analyticAt] with t h h'
      exact h.comp t h'.differentiableAt
    simp only [Matrix.of_apply, ((w161593 r).2 _ _).1, trace, diag_apply, Matrix.mul_apply (M := (θ (Φ t₀) (v a))ᴴ)]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (z j i)
  filter_upwards [h₀.bound, w079063.continuousAt.eventually du, ev 1, ev (C * K ^ 3), ev (c * K)] with t a1 a2 w560602 w142267 a7
  refine ⟨_, fun a b => by rw [sub_self, norm_zero]; positivity, ?_⟩
  rw [← sub_smul_dslope] at a2
  obtain ⟨δ, hδ⟩ : ∃ δ, dslope Φ t₀ t = η + δ := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hδ] at a1 a2
  rw [add_sub_cancel_left] at a1
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at w560602
  have w959505 : ‖s • (η + δ)‖ ≤ K * ‖s‖ := by
    rw [norm_smul, mul_comm, hK]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith [mul_le_of_le_one_right w109557 w560602.le])) u0
  have w209388 : C * ‖s • (η + δ)‖ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have w975244 : ‖v821038 (θ (Φ t₀) (s • (η + δ)))‖ ≤ c * K * ‖s‖ := (hc _).trans ((mul_le_mul_of_nonneg_left w959505 c0).trans_eq (mul_assoc _ _ _).symm)
  have w748634 : ‖v821038 (θ (Φ t₀) (s • (η + δ)))‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) w975244 4).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 w560602.le (by norm_num)) (by positivity))
  have R : ‖v821038 (θ (Φ t₀) (s • δ))‖ ≤ c * C₀ * ‖s‖ ^ 2 := (hc _).trans (by
    rw [norm_smul, mul_assoc, sq, ← mul_assoc C₀, mul_comm ‖s‖ ‖δ‖]
    gcongr)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) (w553964 r p _ _ _ (fun a => θ (Φ t₀) (v a)) (fun b => θ (Φ t) (ξ b t)) _ a2
    (fun a => ⟨hg.comm _ m _ _, on.1 a⟩) (by positivity)
    (w209388.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 w560602.le three_ne_zero) (by positivity)).trans w142267.le)) (w975244.trans a7.le))
  have s1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w067924 (θ (Φ t₀) η) _ (θ (Φ t₀) (v a)) s (on.1 a) R
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ, ← map_smul, ← map_add, ← smul_add] at s1
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left w209388 p0, mul_le_mul_of_nonneg_left w748634 p0]

end w675311.w776185
