import Mathlib

namespace w242173.K

open Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E}

section
open Complex Metric Set

theorem w056077 {T : Type} [TopologicalSpace T] [CompactSpace T] {g : ℂ → C(T, F)} {ρ : ℝ}
    (h0 : 0 < ρ) (hc : ContinuousOn g (closedBall 0 ρ))
    (hd : ∀ θ, DifferentiableOn ℂ (fun s => g s θ) (closedBall 0 ρ)) : DifferentiableAt ℂ g 0 := by
  lift ρ to NNReal using h0.le
  have h1 := (hasFPowerSeriesOn_cauchy_integral
    ((hc.mono sphere_subset_closedBall).circleIntegrable h0.le) h0).analyticAt.differentiableAt
  refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem (ball_mem_nhds 0 h0) fun w hw => ?_)
  have h2 : CircleIntegrable (fun z => (z - w)⁻¹ • g z) 0 ρ :=
    (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz e => by
      have e' : z = w := sub_eq_zero.1 e
      exact (mem_ball.1 hw).ne (e' ▸ mem_sphere.1 hz)).smul
      (hc.mono sphere_subset_closedBall)).circleIntegrable h0.le
  ext θ
  have h3 := (ContinuousMap.evalCLM ℂ θ).intervalIntegral_comp_comm h2.out
  have h4 := (hd θ).circleIntegral_sub_inv_smul hw
  rw [ContinuousMap.smul_apply]
  refine Eq.trans ?_ (congrArg _ h3)
  refine Eq.trans ?_ (congrArg _ h4.symm)
  rw [inv_smul_smul₀ two_pi_I_ne_zero]

omit [FiniteDimensional ℂ E] in
theorem w374707 {U : Set (E × ℂ)} (hU : IsOpen U) {f : E × ℂ → F} (hc : ContinuousOn f U)
    (hl : ∀ u ∈ U, ∀ t, DifferentiableAt ℂ (fun s : ℂ => f (u + s • t)) 0)
    (ih : ∀ {V : Set E}, IsOpen V → ∀ g : E → C(Icc 0 (2 * Real.pi), F), ContinuousOn g V →
      (∀ u ∈ V, ∀ t, DifferentiableAt ℂ (fun s : ℂ => g (u + s • t)) 0) → AnalyticOnNhd ℂ g V) :
    AnalyticOnNhd ℂ f U := by
  rintro ⟨a, b⟩ hu
  obtain ⟨r, w575353, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hu)
  rw [← closedBall_prod_same] at hr
  have line : ∀ (u t : E × ℂ) (s : ℂ), u + s • t ∈ U →
      DifferentiableAt ℂ (fun s : ℂ => f (u + s • t)) s := fun u t s h => by
    have := DifferentiableAt.comp s (g := fun σ : ℂ => f (u + s • t + σ • t)) (f := fun z => z - s)
      (by simpa using hl _ h t) (by fun_prop)
    rwa [show (fun σ : ℂ => f (u + s • t + σ • t)) ∘ (fun z => z - s) = fun z => f (u + z • t) from
      funext fun z => by simp [sub_smul]] at this
  have w066308 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let T := Icc 0 (2 * Real.pi)
  let γ : C(T, ℂ) := ⟨fun θ => circleMap b r θ, by fun_prop⟩
  have w674276 : ∀ θ, γ θ ∈ sphere b r := fun θ => circleMap_mem_sphere b w575353.le _
  have mem : ∀ x ∈ ball a r, ∀ θ, (x, γ θ) ∈ U := fun x hx θ =>
    hr ⟨ball_subset_closedBall hx, sphere_subset_closedBall (w674276 θ)⟩
  let Φ : E → C(T, F) := fun x => ContinuousMap.mkD (fun θ => f (x, γ θ)) 0
  have w233421 : ∀ x ∈ ball a r, ∀ θ, Φ x θ = f (x, γ θ) := fun x hx θ =>
    ContinuousMap.mkD_apply_of_continuous (hc.comp_continuous (by fun_prop) (mem x hx))
  have w712057 : ContinuousOn Φ (ball a r) := ContinuousMap.continuousOn_mkD_of_uncurry _ _
    (hc.comp (f := fun z : E × T => (z.1, γ z.2)) (by fun_prop) fun z hz => mem _ hz.1 _)
  have w278799 := ih isOpen_ball Φ w712057 (fun x hx t => by
    obtain ⟨ρ, w873201, hρ⟩ := nhds_basis_closedBall.mem_iff.1 ((show Continuous fun s : ℂ => x + s • t by
      fun_prop).continuousAt (x := 0).preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hx)))
    refine w056077 w873201 (w712057.comp (by fun_prop) hρ) fun θ => DifferentiableOn.congr
      (f := fun s : ℂ => f ((x, γ θ) + s • (t, 0))) (fun s hs => (line _ _ s ?_).differentiableWithinAt)
      fun s hs => ?_
    · simpa using mem _ (hρ hs) θ
    · simpa using w233421 _ (hρ hs) θ) a (mem_ball_self w575353)
  have int : ∀ φ : C(T, F), IntervalIntegrable (fun θ => φ (projIcc _ _ w066308 θ))
      MeasureTheory.volume 0 (2 * Real.pi) := fun φ =>
    (φ.continuous.comp continuous_projIcc).intervalIntegrable _ _
  let L : C(T, F) →L[ℂ] F := LinearMap.mkContinuous
    ⟨⟨fun φ => ∫ θ in (0 : ℝ)..2 * Real.pi, φ (projIcc _ _ w066308 θ), fun φ ψ =>
      intervalIntegral.integral_add (int φ) (int ψ)⟩, fun c φ => intervalIntegral.integral_smul c _⟩
    |2 * Real.pi - 0| fun φ => (intervalIntegral.norm_integral_le_of_norm_le_const
      fun θ _ => φ.norm_coe_le_norm _).trans_eq (mul_comm _ _)
  let δ : C(T, ℂ) := ⟨fun θ => circleMap 0 r θ * I, by fun_prop⟩
  have un : ∀ s ∈ ball b r, IsUnit (γ - algebraMap ℂ C(T, ℂ) s) := fun s hs =>
    (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun θ e => by
      have : γ θ = s := by simpa [sub_eq_zero] using e
      exact (mem_ball.1 hs).ne (this ▸ mem_sphere.1 (w674276 θ))
  have : IsBoundedSMul C(T, ℂ) C(T, F) := IsBoundedSMul.of_norm_smul_le fun k φ =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun θ => (norm_smul_le (k θ) (φ θ)).trans
      (mul_le_mul (k.norm_coe_le_norm θ) (φ.norm_coe_le_norm θ) (norm_nonneg _) (norm_nonneg _))
  have : IsScalarTower ℂ C(T, ℂ) C(T, F) := ⟨fun c k φ => ContinuousMap.ext fun θ =>
    smul_assoc c (k θ) (φ θ)⟩
  have w456038 : AnalyticAt ℂ (fun z : E × ℂ => Ring.inverse (γ - algebraMap ℂ C(T, ℂ) z.2)) (a, b) :=
    (analyticAt_inverse (un b (mem_ball_self w575353)).unit).comp_of_eq (analyticAt_const.sub
      (((algebraMapCLM ℂ C(T, ℂ)).analyticAt b).comp_of_eq analyticAt_snd rfl)) rfl
  have w475049 : AnalyticAt ℂ (fun z : E × ℂ => (2 * Real.pi * I : ℂ)⁻¹ •
      L ((δ * Ring.inverse (γ - algebraMap ℂ C(T, ℂ) z.2)) • Φ z.1)) (a, b) :=
    analyticAt_const.smul ((L.analyticAt _).comp
      ((analyticAt_const.mul w456038).smul (w278799.comp_of_eq analyticAt_fst rfl)))
  refine w475049.congr (Filter.eventually_of_mem (prod_mem_nhds (ball_mem_nhds a w575353)
    (ball_mem_nhds b w575353)) ?_)
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  have h1 : DifferentiableOn ℂ (fun w => f (x, w)) (closedBall b r) := fun w hw => by
    have := line (x, 0) (0, 1) w (by
      simpa using hr (show (x, w) ∈ _ from ⟨ball_subset_closedBall hx, hw⟩))
    simpa using this.differentiableWithinAt
  rw [inv_smul_eq_iff₀ two_pi_I_ne_zero, ← h1.circleIntegral_sub_inv_smul hs]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le w066308] at hθ
  have h2 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (un s hs)) ⟨θ, hθ⟩
  simp only [projIcc_of_mem w066308 hθ, deriv_circleMap]
  show (δ ⟨θ, hθ⟩ * Ring.inverse (γ - algebraMap ℂ C(T, ℂ) s) ⟨θ, hθ⟩) • Φ x ⟨θ, hθ⟩ = _
  rw [w233421 x hx, eq_inv_of_mul_eq_one_right h2, mul_smul]
  simp [γ, δ]

end

theorem w744944 (n : ℕ) : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E},
    Module.finrank ℂ E = n → IsOpen U → ∀ f : E → F, ContinuousOn f U →
    (∀ u ∈ U, ∀ t : E, DifferentiableAt ℂ (fun s : ℂ => f (u + s • t)) 0) →
    AnalyticOnNhd ℂ f U := by
  induction n with
  | zero =>
    intro E F _ _ _ _ _ _ U h _ f _ _
    have := Module.finrank_zero_iff.1 h
    rw [show f = fun _ => f 0 from funext fun x => congrArg f (Subsingleton.elim _ _)]
    exact analyticOnNhd_const
  | succ n ih =>
    intro E F _ _ _ _ _ _ U h hU f hc hl u hu
    let e : ((Fin n → ℂ) × ℂ) ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [h])
    have := w374707 (hU.preimage e.continuous) (f := f ∘ e)
      (hc.comp e.continuous.continuousOn fun _ h => h) (fun v w573381 t => by simpa using hl _ w573381 (e t))
      (fun hV g => ih (by simp) hV g) (e.symm u) (by simpa using hu)
    simpa [Function.comp_def] using this.comp (e.symm.analyticAt u)

theorem w823796 (hU : IsOpen U) {f : E → F} (hc : ContinuousOn f U)
    (hl : ∀ u ∈ U, ∀ t : E, DifferentiableAt ℂ (fun s : ℂ => f (u + s • t)) 0) :
    AnalyticOnNhd ℂ f U := by
  exact w744944 _ rfl hU f hc hl

theorem w605986 (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  refine w823796 hU hf.continuousOn fun u hu t => DifferentiableAt.comp (0 : ℂ) (g := f) ?_ (by fun_prop)
  simpa using hf.differentiableAt (hU.mem_nhds hu)

theorem w168680 (hU : IsOpen U) {ι : Type} {f : ι → E → F}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ u ∈ U, ∃ b : ι → ℝ, Summable b ∧ ∀ᶠ x in 𝓝 u, ∀ i, ‖f i x‖ ≤ b i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  intro u hu
  obtain ⟨b, h1, h2⟩ := hb u hu
  obtain ⟨V, h3, h4, h5⟩ := mem_nhds_iff.1 (h2.and (hU.mem_nhds hu))
  refine w823796 h4 (continuousOn_tsum (fun i => (hf i).continuousOn.mono fun x hx => (h3 hx).2) h1
    fun i x hx => (h3 hx).1 i) (fun v w573381 t => ?_) u h5
  have w911673 : IsOpen {s : ℂ | v + s • t ∈ V} := h4.preimage (by fun_prop)
  exact (Complex.differentiableOn_tsum_of_summable_norm (F := fun i s => f i (v + s • t)) h1
    (fun i => (hf i).comp (by fun_prop) fun s hs => (h3 hs).2) w911673
    fun i s hs => (h3 hs).1 i).differentiableAt (w911673.mem_nhds (by simpa using w573381))

end w242173.K
