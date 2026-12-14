import Mathlib

noncomputable section

open Metric Set Filter Topology Asymptotics

namespace w439130.w772194.w168665

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem w521641 {F : E × ℂ → ℂ} {t : E → ℂ} {x₁ : E} {μ : ℂ} {K : ℝ}
    (hF : DifferentiableAt ℂ F (x₁, t x₁)) (hμ : HasDerivAt (fun s => F (x₁, s)) μ (t x₁))
    (hμ0 : μ ≠ 0) (w579418 : ∀ᶠ x in 𝓝 x₁, F (x, t x) = 0)
    (hlip : ∀ᶠ x in 𝓝 x₁, ‖t x - t x₁‖ ≤ K * ‖x - x₁‖) : DifferentiableAt ℂ t x₁ := by
  obtain ⟨D, hD⟩ := hF
  have w353612 : D ((0 : E), (1 : ℂ)) = μ := by
    have h1 : HasDerivAt (fun s : ℂ => ((x₁, s) : E × ℂ)) ((0 : E), (1 : ℂ)) (t x₁) :=
      (hasDerivAt_const (t x₁) x₁).prodMk (hasDerivAt_id (t x₁))
    exact (hD.comp_hasDerivAt (t x₁) h1).unique hμ
  have w619423 : (fun x => t x - t x₁) =O[𝓝 x₁] (fun x => x - x₁) := IsBigO.of_bound K hlip
  have ht : Tendsto t (𝓝 x₁) (𝓝 (t x₁)) := by
    have h0 : Tendsto (fun x => x - x₁) (𝓝 x₁) (𝓝 0) := by
      simpa using (tendsto_id.sub_const x₁ : Tendsto (fun x => x - x₁) (𝓝 x₁) (𝓝 (x₁ - x₁)))
    have := (w619423.trans_tendsto h0).add_const (t x₁)
    simpa using this
  have htend : Tendsto (fun x => ((x, t x) : E × ℂ)) (𝓝 x₁) (𝓝 (x₁, t x₁)) :=
    tendsto_id.prodMk_nhds ht
  have w286148 : (fun x => ((x, t x) : E × ℂ) - (x₁, t x₁)) =O[𝓝 x₁] (fun x => x - x₁) := by
    have : (fun x => ((x - x₁, t x - t x₁) : E × ℂ)) =O[𝓝 x₁] (fun x => x - x₁) :=
      (isBigO_refl _ _).prod_left w619423
    simpa [Prod.mk_sub_mk] using this
  have hlo := ((hasFDerivAt_iff_isLittleO.mp hD).comp_tendsto htend).trans_isBigO w286148
  refine ⟨-(μ⁻¹) • D.comp (ContinuousLinearMap.inl ℂ E ℂ), HasFDerivAt.of_isLittleO ?_⟩
  refine (hlo.const_mul_left (-(μ⁻¹))).congr' ?_ (EventuallyEq.refl _ _)
  have h0 : F (x₁, t x₁) = 0 := w579418.self_of_nhds
  filter_upwards [w579418] with x hx
  have hsplit : D ((x, t x) - (x₁, t x₁)) = D (x - x₁, 0) + (t x - t x₁) * μ := by
    have : ((x, t x) - (x₁, t x₁) : E × ℂ) = (x - x₁, 0) + (t x - t x₁) • ((0 : E), (1 : ℂ)) := by
      ext <;> simp
    rw [this, D.map_add, D.map_smul, w353612, smul_eq_mul]
  simp only [Function.comp_apply, hx, h0, hsplit, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  field_simp
  ring

theorem v263823 {F F' : E × ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF' : ∀ x s, HasDerivAt (fun s => F (x, s)) (F' (x, s)) s)
    {x₀ : E} {s₀ lam : ℂ} {r ρ L : ℝ} (w605702 : lam ≠ 0)
    (w197245 : ∀ x ∈ ball x₀ r, ∀ s ∈ closedBall s₀ ρ, ‖F' (x, s) - lam‖ ≤ ‖lam‖ / 2)
    (hstart : ∀ x ∈ ball x₀ r, 2 * ‖F (x, s₀)‖ < ‖lam‖ * ρ)
    (hlip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ∀ s ∈ closedBall s₀ ρ,
      ‖F (x, s) - F (y, s)‖ ≤ L * ‖x - y‖) :
    ∃ t : E → ℂ, DifferentiableOn ℂ t (ball x₀ r) ∧ ∀ x ∈ ball x₀ r, F (x, t x) = 0 ∧
      ‖t x - s₀‖ * ‖lam‖ ≤ 2 * ‖F (x, s₀)‖ ∧ ∀ s ∈ closedBall s₀ ρ, F (x, s) = 0 → s = t x := by
  have w078144 : 0 < ‖lam‖ := norm_pos_iff.mpr w605702
  have w168209 : ∀ x ∈ ball x₀ r, ∀ s ∈ closedBall s₀ ρ, ∀ s' ∈ closedBall s₀ ρ,
      ‖(lam * s - F (x, s)) - (lam * s' - F (x, s'))‖ ≤ ‖lam‖ / 2 * ‖s - s'‖ := by
    intro x hx s hs s' hs'
    refine (convex_closedBall s₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => lam * s - F (x, s)) (f' := fun s => lam * 1 - F' (x, s))
      (fun s _ => (((hasDerivAt_id' s).const_mul lam).sub (hF' x s)).hasDerivWithinAt)
      (fun s hs => ?_) hs' hs
    rw [mul_one, norm_sub_rev]
    exact w197245 x hx s hs
  have hρ : ∀ x ∈ ball x₀ r, s₀ ∈ closedBall s₀ ρ := by
    intro x hx
    refine mem_closedBall_self ?_
    by_contra h
    have h : ρ < 0 := lt_of_not_ge h
    have := hstart x hx
    nlinarith [norm_nonneg (F (x, s₀))]
  have w432456 : ∀ x ∈ ball x₀ r, ∃ s ∈ closedBall s₀ ρ, F (x, s) = 0 := by
    intro x hx
    set T : ℂ → ℂ := fun s => s - F (x, s) / lam with w921673
    have hT : ∀ s ∈ closedBall s₀ ρ, ∀ s' ∈ closedBall s₀ ρ, ‖T s - T s'‖ ≤ 2⁻¹ * ‖s - s'‖ := by
      intro s hs s' hs'
      have h := w168209 x hx s hs s' hs'
      have : T s - T s' = ((lam * s - F (x, s)) - (lam * s' - F (x, s'))) / lam := by
        simp only [w921673]
        field_simp
      rw [this, norm_div, div_le_iff₀ w078144]
      calc _ ≤ ‖lam‖ / 2 * ‖s - s'‖ := h
        _ = _ := by ring
    have hs₀ := hρ x hx
    have hT₀ : ‖T s₀ - s₀‖ < ρ / 2 := by
      have : T s₀ - s₀ = -(F (x, s₀) / lam) := by simp [w921673]
      rw [this, norm_neg, norm_div, div_lt_iff₀ w078144]
      linarith [hstart x hx]
    have hmaps : MapsTo T (closedBall s₀ ρ) (closedBall s₀ ρ) := by
      intro s hs
      have hsn := mem_closedBall_iff_norm.mp hs
      rw [mem_closedBall_iff_norm]
      calc ‖T s - s₀‖ ≤ ‖T s - T s₀‖ + ‖T s₀ - s₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2⁻¹ * ‖s - s₀‖ + ρ / 2 := add_le_add (hT s hs s₀ hs₀) hT₀.le
        _ ≤ ρ := by linarith
    have hK : ContractingWith (2⁻¹ : NNReal) (hmaps.restrict T _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, NNReal.coe_inv,
        NNReal.coe_ofNat]
      exact hT a a.2 b b.2
    obtain ⟨y, hy, hfix, -⟩ :=
      ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hK hs₀
        (edist_ne_top _ _)
    refine ⟨y, hy, ?_⟩
    have h1 : T y = y := hfix
    simp only [w921673, sub_eq_self, div_eq_zero_iff] at h1
    exact h1.resolve_right w605702
  choose! t w038255 w342257 using w432456
  have huniq : ∀ x ∈ ball x₀ r, ∀ s ∈ closedBall s₀ ρ, ∀ s' ∈ closedBall s₀ ρ,
      F (x, s) = 0 → F (x, s') = 0 → s = s' := by
    intro x hx s hs s' hs' h h'
    have h1 := w168209 x hx s hs s' hs'
    rw [h, h', sub_zero, sub_zero, ← mul_sub, norm_mul] at h1
    have h2 : ‖s - s'‖ = 0 := by nlinarith [norm_nonneg (s - s')]
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  have w988016 : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖t x - t y‖ * ‖lam‖ ≤ 2 * L * ‖x - y‖ := by
    intro x hx y hy
    have h1 := w168209 x hx (t x) (w038255 x hx) (t y) (w038255 y hy)
    have h2 := hlip x hx y hy (t y) (w038255 y hy)
    rw [w342257 y hy, sub_zero] at h2
    have h3 : (lam * t x - F (x, t x)) - (lam * t y - F (x, t y)) = lam * (t x - t y) + F (x, t y) := by
      rw [w342257 x hx]; ring
    rw [h3] at h1
    have h4 : ‖lam * (t x - t y)‖ ≤ ‖lam * (t x - t y) + F (x, t y)‖ + ‖F (x, t y)‖ := by
      have := norm_sub_le (lam * (t x - t y) + F (x, t y)) (F (x, t y))
      simpa using this
    rw [norm_mul] at h4
    nlinarith [norm_nonneg (t x - t y)]
  refine ⟨t, fun x₁ hx₁ => ?_, fun x hx => ⟨w342257 x hx, ?_, fun s hs h => huniq x hx s hs _ (w038255 x hx) h (w342257 x hx)⟩⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    have hnhds : ball x₀ r ∈ 𝓝 x₁ := isOpen_ball.mem_nhds hx₁
    have hμ0 : F' (x₁, t x₁) ≠ 0 := by
      intro h0
      have := w197245 x₁ hx₁ (t x₁) (w038255 x₁ hx₁)
      rw [h0, zero_sub, norm_neg] at this
      linarith
    refine w521641 (K := 2 * L / ‖lam‖) (hF _) (hF' x₁ (t x₁)) hμ0 ?_ ?_
    · filter_upwards [hnhds] with x hx
      exact w342257 x hx
    · filter_upwards [hnhds] with x hx
      rw [div_mul_eq_mul_div, le_div_iff₀ w078144]
      exact w988016 x hx x₁ hx₁
  · have h1 := w168209 x hx (t x) (w038255 x hx) s₀ (hρ x hx)
    have h3 : (lam * t x - F (x, t x)) - (lam * s₀ - F (x, s₀)) = lam * (t x - s₀) + F (x, s₀) := by
      rw [w342257 x hx]; ring
    rw [h3] at h1
    have h4 : ‖lam * (t x - s₀)‖ ≤ ‖lam * (t x - s₀) + F (x, s₀)‖ + ‖F (x, s₀)‖ := by
      have := norm_sub_le (lam * (t x - s₀) + F (x, s₀)) (F (x, s₀))
      simpa using this
    rw [norm_mul] at h4
    nlinarith [norm_nonneg (t x - s₀)]

end w439130.w772194.w168665
