import P.M94968

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
namespace v739701
variable {r : ℕ}

theorem v233583 (w161593 : w211864) {T U V : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (h : w101243 T U V ε) :
    ‖v821038 (Uᴴ * U - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) ∧ ‖v821038 (Vᴴ * V - 1)‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := by
  have l := (w161593 r).2
  have one : ∀ j, w142498 (fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j) = 1 := fun j => by simp [w142498, one_apply, apply_ite (‖·‖ : ℂ → ℝ)]
  have a : ‖v821038 U‖ ^ 2 + ‖v821038 V‖ ^ 2 ≤ 2 * r * (1 + ε) := by
    have p := (l U 1).2.2.2.1
    have q := (l V 1).2.2.2.1
    rw [mul_one] at p q
    rw [p, q, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (1 + ε)) fun j _ => ?_).trans_eq (by simp; ring)
    have p := h.2.1 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    have q := h.2.2 fun i => (1 : Matrix (Fin r) (Fin r) ℂ) i j
    rw [one] at p q
    linarith
  have b : ‖v821038 (V - U)‖ ^ 2 ≤ 2 * r * ε := by
    rw [map_sub, norm_sub_sq (𝕜 := ℂ), (l V U).1, h.1]
    simp only [trace_one, Fintype.card_fin, RCLike.natCast_re]
    linarith
  have c : ∀ X Z : Matrix (Fin r) (Fin r) ℂ, ‖v821038 X‖ ≤ ‖v821038 (V - U)‖ * ‖v821038 Z‖ → ‖v821038 Z‖ ^ 2 ≤ 2 * r * (1 + ε) → ‖v821038 X‖ ^ 2 ≤ 2 * r * ε * (2 * r * (1 + ε)) := fun X Z p q =>
    (pow_le_pow_left₀ (norm_nonneg _) p 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul b q (sq_nonneg _) ((sq_nonneg _).trans b)))
  refine ⟨c _ U ?_ (by linarith [sq_nonneg ‖v821038 V‖]), c _ V ?_ (by linarith [sq_nonneg ‖v821038 U‖])⟩
  · rw [← neg_sub, map_neg, norm_neg, ← h.1, ← Matrix.sub_mul, ← conjTranspose_sub, ← (l (V - U) 1).2.2.1]
    exact (l _ _).2.1
  · rw [← h.1, ← Matrix.mul_sub, mul_comm ‖v821038 (V - U)‖, ← (l V 1).2.2.1]
    exact (l _ _).2.1

variable {B : Type} [NormedAddCommGroup B]
theorem v046139 {G : B → Matrix (Fin r) (Fin r) ℂ} {s : B} {C : ℝ} (e : G s = 1)
    (h : ∀ᶠ t in 𝓝 s, ‖v821038 (G t - 1)‖ ^ 2 ≤ 2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) : ContinuousAt G s := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  show Tendsto (fun t => ‖G t i j - G s i j‖) (𝓝 s) (𝓝 0)
  rw [e]
  have c : Continuous fun t : B => √(2 * r * (C * ‖t - s‖ ^ 3) * (2 * r * (1 + C * ‖t - s‖ ^ 3))) := by fun_prop
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h.mono fun t p => (PiLp.norm_apply_le (v821038 (G t - 1)) (i, j)).trans (Real.le_sqrt_of_sq_le p))
    (c.tendsto' s 0 (by simp))
end v739701

theorem w158379 : w211864 → w590136 := by
  intro w161593 B _ _ _ n r O θ 𝓗 h
  refine ⟨⟨h.isOpen, h.comm, h.nil, h.w779923, fun s m => ?_⟩, fun s m => ?_⟩
  all_goals
    obtain ⟨C, A, Y, c0, a1, w223984, d, f, g⟩ := h.frame s m
    have w136914 : ∀ᶠ t in 𝓝 s, A t * (Y t)ᴴ = 1 := d.mono fun t p => mul_eq_one_comm.1 p.1
  · refine ⟨C, A, Y, c0, a1, w223984, d, f, fun x p => ?_⟩
    change v893965 θ 𝓗 s x at p
    induction p with
    | base Ω p => exact g Ω p
    | field x v _ ih =>
      filter_upwards [ih, eventually_all.2 fun i => eventually_all.2 (f v i), w136914.eventually_nhds] with t p q e
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun t => ((Y t)ᴴ * θ t v * A t) *ᵥ ((Y t)ᴴ *ᵥ x t))
        (differentiableAt_pi.2 fun i => DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => (q i j).mul (differentiableAt_pi.1 p j)) (e.mono fun u e => ?_)
      simp only [mulVec_mulVec, Matrix.mul_assoc, e, Matrix.mul_one]
    | add x y _ _ p q =>
      filter_upwards [p, q] with t p q
      simpa only [Pi.add_apply, mulVec_add] using p.fun_add q
    | smul x u o _ p =>
      filter_upwards [o, p] with t o p
      simpa only [mulVec_smul] using o.fun_smul p
  · have w929975 := v739701.v046139 (G := fun t => (A t)ᴴ * A t) (by simp [a1]) (d.mono fun t p => (v739701.v233583 w161593 p).1)
    have w234395 := v739701.v046139 (G := fun t => (Y t)ᴴ * Y t) (by simp [w223984]) (d.mono fun t p => (v739701.v233583 w161593 p).2)
    have w335936 : ∀ v, ContinuousAt (fun t => (Y t)ᴴ * θ t v * A t) s := fun v =>
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (f v i j).self_of_nhds.continuousAt
    refine ⟨fun v w => ?_, fun x p y q => ?_⟩
    · refine ((continuous_id (X := Matrix (Fin r) (Fin r) ℂ)).matrix_trace.continuousAt.comp ((((w335936 v).star.mul w929975).mul (w335936 w)).mul w234395)).congr (w136914.mono fun t e => ?_)
      have e' : Y t * (A t)ᴴ = 1 := by simpa using congrArg conjTranspose e
      show trace (((Y t)ᴴ * θ t v * A t)ᴴ * ((A t)ᴴ * A t) * ((Y t)ᴴ * θ t w * A t) * ((Y t)ᴴ * Y t)) = ⟪v821038 (θ t v), v821038 (θ t w)⟫_ℂ
      rw [((w161593 r).2 _ _).1, ← Matrix.mul_assoc _ _ (Y t), trace_mul_comm]
      have k : ∀ Z : Matrix (Fin r) (Fin r) ℂ, A t * ((Y t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
      have k' : ∀ Z : Matrix (Fin r) (Fin r) ℂ, Y t * ((A t)ᴴ * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e', Matrix.one_mul]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, e, Matrix.mul_one, k, k']
    · have c : Continuous fun p : (Fin r → ℂ) × Matrix (Fin r) (Fin r) ℂ × (Fin r → ℂ) => star p.1 ⬝ᵥ p.2.1 *ᵥ p.2.2 :=
        continuous_fst.star.dotProduct (continuous_snd.fst.matrix_mulVec continuous_snd.snd)
      refine (c.continuousAt.comp ((g x p).self_of_nhds.continuousAt.prodMk (w929975.prodMk (g y q).self_of_nhds.continuousAt))).congr (w136914.mono fun t e => ?_)
      show star ((Y t)ᴴ *ᵥ x t) ⬝ᵥ ((A t)ᴴ * A t) *ᵥ ((Y t)ᴴ *ᵥ y t) = ⟪ev (x t), ev (y t)⟫_ℂ
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mulVec_mulVec, mulVec_mulVec, e, one_mulVec, one_mulVec, dotProduct_comm]
      exact (EuclideanSpace.inner_toLp_toLp _ _).symm
end w675311.w776185
