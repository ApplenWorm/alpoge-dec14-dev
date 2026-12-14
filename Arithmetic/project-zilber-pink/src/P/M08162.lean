import P.M89540

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w341589
open MvPolynomial Filter Topology
open w810138 (w478944)
theorem w300764 : w534564 := fun N κ μ _ _ Ω θ k a₀ op w464246 li w450000 h w136914 => ⟨v392561 w450000 h w136914, fun a g v m q₀ r => by
  have cn := (w726966 g.hom w450000 Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, w747348, w583709, w462446⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ w915899 Ω fun v => v644959 a₀ (θ v)) →
      w478944 (v644959 a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), w478944 (v644959 a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' w136914 m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (w503189 P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have w823203 : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ v644959 P, a1.comp (w503189 P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, w223984, r⟩
      have := (c y w223984 q r).2 h2
      exact v749107 (w888275 h (v749107 (h1 ⟨y, w223984, this⟩) (w603763 this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp w823203)).eventually a3, w823203.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • v644959 a (θ u)) v := ((w503189 a _).comp (w464246 v m)).fun_const_smul
  have e0 : Ψ (s • v644959 a (θ v)) = v₀ := w462446.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • v644959 a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ w747348.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have w456038 : ∀ᶠ u in 𝓝 v, w478944 (v644959 a₀ (θ (Φ u))) (v644959 a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually w583709, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ v749107 (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (w603763 ⟨s, s0, rfl⟩)
  obtain ⟨J, w630743, w367541, w030712⟩ := w387650 f2 fun w w579066 => by
    obtain ⟨l, rfl, d⟩ := v532100 v w
    have w344057 := d.continuousAt.tendsto
    have d1 := (w464246 _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((w503189 a₀ _).comp (w464246 _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [w579066, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := w456038.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w136914 _ m₀).1
    have w694113 := fun i => v597811 (((v505063 d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((v505063 d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((w344057.eventually w456038).mono fun t ⟨s, _, e⟩ => by
        show v644959 a (θ (l t)) i * v644959 a₀ (θ (Φ (l t))) j - v644959 a (θ (l t)) j * v644959 a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at w694113 e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * v644959 a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 w450000.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, w586492, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, w478944 (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.w729444 _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := v597811 (v505063 g1 G) ((g2.and (w344057.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [w586492] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, w664255 (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [w694113, ← hb, show eval (θ (l 0)) (a i) = c * v644959 a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have w485701 := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 w586492.symm
    rw [map_zero] at w485701
    exact d.unique (w485701.congr_of_eventuallyEq ((((w344057.prodMk_nhds (w586492 ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have w033666 : J v₀ = v := e1 ▸ w367541.self_of_nhds
  rw [e1] at w630743 w030712
  have t1 : Tendsto Ψ (𝓝 (s • v644959 a (θ v))) (𝓝 v₀) := e0 ▸ w747348.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := w033666 ▸ w630743.continuousAt.tendsto
  have w823203 : Tendsto Prod.fst (𝓝 (v, s • v644959 a (θ v))) (𝓝 v) := continuousAt_fst
  have w748634 : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, w630743.comp_of_eq w747348 e0, ?_, ?_⟩
  · filter_upwards [w583709, t1.eventually w030712, (t2.comp t1).eventually w456038] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact v749107 (w603763 h3) (h1 (cn.le u))
  · filter_upwards [((w748634.comp w823203).prodMk_nhds continuousAt_snd).eventually w462446, w823203.eventually w456038, w823203.eventually w367541] with z h1 h2 h3 u
    exact (congrArg J (h1 (v749107 h2 u))).trans h3⟩

end w399838.w909238.w341589
