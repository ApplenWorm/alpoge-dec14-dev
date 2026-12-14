import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.Order
import P.M09129

namespace w403962.w730371

open Filter Topology Metric Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem w730933 {f g : E → ℂ} {w : E} (hf : ContinuousAt f w)
    (hg : ContinuousAt g w)
    (h : ∃ᶠ z in 𝓝 w, f z = g z) : f w = g w := tendsto_nhds_unique_of_frequently_eq hf hg h

theorem w786598 {V : Set E} (hV : IsOpen V) {a q : E →
    ℂ} (hq : ∀ w ∈ V, ∃ᶠ z in 𝓝 w, q z ≠ 0)
    (h : ∀ w ∈ V, ∃ c : E → ℂ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ c z ∧ a z = c z * q z) :
    ∃ c, DifferentiableOn ℂ c V ∧ ∀ z ∈ V, a z = c z * q z := by
  choose! c hc using h
  refine ⟨fun z => c z z, fun w hw => ?_, fun z hz => (hc z hz).self_of_nhds.2⟩
  refine ((hc w hw).self_of_nhds.1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hc w hw).eventually_nhds, hV.mem_nhds hw] with z h1 h2
  exact w730933 (hc z h2).self_of_nhds.1.continuousAt
    h1.self_of_nhds.1.continuousAt
    (((hq z h2).and_eventually (h1.and (hc z h2))).mono fun y k =>
      mul_right_cancel₀ k.1 (k.2.2.2.symm.trans k.2.1.2))

variable [FiniteDimensional ℂ E]

theorem w648844 {x y : E} {η : ℝ} {f : E →
    ℂ} (hf : DifferentiableOn ℂ f (ball x η))
    (hy : y ∈ ball x η) (h : f y ≠ 0) : ∀ w ∈ ball x η, ∃ᶠ z in 𝓝 w, f z ≠ 0 := fun _ hw e =>
  h ((w812239 isOpen_ball
    hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x η).isPreconnected hw (e.mono fun _ => not_not.1) hy)

omit [FiniteDimensional ℂ E] in
theorem w254397 {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V)
    {b : E → ℂ}
    (hb : DifferentiableOn ℂ b V) (h0 : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ v : E, ∃ᶠ ζ : ℂ in 𝓝 0, b (x + ζ • v) ≠ 0 := by
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨y, w253539, w223984⟩ := (h0.and_eventually (ball_mem_nhds x (half_pos ε0))).exists
  refine ⟨y - x, w648844 (x := 0) (y := 1) (η := 2)
    (f := fun ζ => b (x + ζ • (y - x)))
    (hb.comp (by fun_prop) fun ζ hζ => hε ?_) (by simp) (by simpa using w253539) 0 (by simp)⟩
  rw [dist_eq_norm] at w223984
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
  nlinarith [mem_ball_zero_iff.1 hζ, norm_nonneg ζ, norm_nonneg (y - x)]

theorem w788821 {U : Set (E × ℂ)} (hU : IsOpen U) {F : E × ℂ →
    ℂ} (hF : DifferentiableOn ℂ F U)
    {w : E} {r : ℝ} (hr : 0 ≤ r) (h : ∀ ζ ∈ sphere (0 : ℂ) r, (w, ζ) ∈ U) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(0, r), F (z, ζ)) w := by
  have := FiniteDimensional.proper ℂ E
  have c := (w812239 hU hF).fderiv.continuousOn
  obtain ⟨η, w512593, hη⟩ := nhds_basis_closedBall.mem_iff.1 ((isCompact_sphere (0 : ℂ) r
    ).eventually_forall_of_forall_eventually (x₀ := w) (P := fun z ζ => (z, ζ) ∈ U)
      fun ζ hζ => hU.mem_nhds (h ζ hζ))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall w η).prod (isCompact_sphere (0 : ℂ) r)
    ).exists_bound_of_continuousOn (c.mono fun q hq => hη hq.1 _ hq.2)
  have m := circleMap_mem_sphere 0 hr
  have k : ∀ z ∈ closedBall w η, Continuous fun θ => deriv (circleMap 0 r) θ • F (z,
    circleMap 0 r θ) :=
    fun z hz => by
      simp only [deriv_circleMap]
      exact (by fun_prop : Continuous fun θ => circleMap 0 r θ * I).smul
        (hF.continuousOn.comp_continuous (by fun_prop) fun θ => hη hz _ (m θ))
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (F' := fun z θ => deriv (circleMap 0 r) θ • (fderiv ℂ F (z, circleMap 0 r θ)).comp
      (ContinuousLinearMap.inl ℂ E ℂ)) (bound := fun _ => r * M) (closedBall_mem_nhds w w512593)
    (mem_of_superset (closedBall_mem_nhds w w512593) fun z hz => (k z hz).aestronglyMeasurable)
    ((k w (mem_closedBall_self w512593.le)).intervalIntegrable _ _) (Continuous.aestronglyMeasurable ?_)
    (.of_forall fun θ _ z hz => ?_) intervalIntegrable_const
    (.of_forall fun θ _ z hz => ?_)).differentiableAt
  · simp only [deriv_circleMap]
    exact (by fun_prop : Continuous fun θ => circleMap 0 r θ * I).smul
      ((c.comp_continuous (by fun_prop) fun θ => h _ (m θ)).clm_comp continuous_const)
  · rw [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero,
      abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left (((fderiv ℂ F _).opNorm_comp_le _).trans ?_) hr
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ..)).trans
      (hM (z, _) ⟨hz, m θ⟩)
  · exact ((hF.differentiableAt (hU.mem_nhds (hη hz _ (m θ)))).hasFDerivAt.comp
      (f := fun e => (e, circleMap 0 r θ)) z (hasFDerivAt_prodMk_left z _)).const_smul
      (deriv (circleMap 0 r) θ)

omit [FiniteDimensional ℂ E] in
theorem w648278 {U : Set (E × ℂ)} (hU : IsOpen U) {G : E × ℂ →
    ℂ} (hG : DifferentiableOn ℂ G U)
    {w : E} (hw : (w, 0) ∈ U) (h : ∃ᶠ ζ in 𝓝 0, G (w, ζ) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s η, 0 < s ∧ s < ε ∧ 0 < η ∧ ∀ z ∈ ball w η, (∀ ζ ∈ closedBall (0 : ℂ) s, (z, ζ) ∈ U) ∧
      ∀ ζ ∈ sphere (0 : ℂ) s, G (z, ζ) ≠ 0 := by
  have u : (fun ζ : ℂ => (w, ζ)) ⁻¹' U ∈ 𝓝 0 :=
    (hU.preimage (by fun_prop)).mem_nhds hw
  have ne := ((hG.comp (f := fun ζ : ℂ => (w, ζ)) (by fun_prop) fun _ k => k).analyticAt u
    ).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e => h (e.mono fun _ => not_not.2)
  obtain ⟨ρ, w873201, hρ⟩ := Metric.mem_nhds_iff.1 ((eventually_nhdsWithin_iff.1 ne).and u)
  obtain ⟨s, s0, s1⟩ := exists_between (lt_min w873201 hε)
  have s2 := closedBall_subset_ball (x := (0 : ℂ)) (lt_min_iff.1 s1).1
  have o : IsOpen {w | w ∈ U ∧ G w ≠ 0} :=
    hG.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨η, w512593, hη⟩ := Metric.mem_nhds_iff.1 (((isCompact_closedBall (0 : ℂ) s
    ).eventually_forall_of_forall_eventually (x₀ := w) (P := fun z ζ => (z, ζ) ∈ U)
      fun ζ hζ => hU.mem_nhds (hρ (s2 hζ)).2).and ((isCompact_sphere (0 : ℂ) s
    ).eventually_forall_of_forall_eventually (x₀ := w) (P := fun z ζ => (z, ζ) ∈ U ∧ G (z, ζ) ≠ 0)
      fun ζ hζ => o.mem_nhds ⟨(hρ (s2 (sphere_subset_closedBall hζ))).2,
        (hρ (s2 (sphere_subset_closedBall hζ))).1 (ne_of_mem_sphere hζ s0.ne')⟩))
  exact ⟨s, η, s0, (lt_min_iff.1 s1).2, w512593, fun z hz => ⟨(hη hz).1, fun ζ k => ((hη hz).2 ζ k).2⟩⟩

theorem w128225 {U : Set (E × ℂ)} (hU : IsOpen U) {F G : E × ℂ →
    ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {w : E} {s : ℝ} (hs : 0 < s)
    (h : ∀ ζ ∈ sphere (0 : ℂ) s, (w, ζ) ∈ U ∧ G (w, ζ) ≠ 0) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(0, s), (ζ - 0)⁻¹ * (F (z, ζ) / G (z, ζ))) w :=
  w788821 (U := {q | q ∈ U ∧ G q ≠ 0} ∩ {q | q.2 ≠ 0})
    (F := fun q => (q.2 - 0)⁻¹ * (F q / G q))
    ((hG.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).inter
      (isOpen_ne_fun continuous_snd continuous_const))
    ((DifferentiableOn.inv (by fun_prop) fun q k => by simpa using k.2).mul
      (by
      simp only [div_eq_mul_inv]
      exact (hF.mono fun _ k => k.1.1).mul ((hG.mono fun _ k => k.1.1).inv fun _ k => k.1.2))) hs.le
    fun ζ k => ⟨h ζ k, ne_of_mem_sphere k hs.ne'⟩

theorem w453887 {U : Set (E × ℂ)} (hU : IsOpen U) {F G : E × ℂ →
    ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {w : E} (hw : (w, 0) ∈ U) (h : ∃ᶠ ζ in 𝓝 0, G (w, ζ) ≠ 0)
    (k : ∀ s > 0, ∀ᶠ y in 𝓝 w, ∃ᶠ z in 𝓝 y, (∀ ζ ∈ ball (0 : ℂ) s, (z, ζ) ∈ U) →
      ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ ζ ∈ ball (0 : ℂ) s, F (z, ζ) = c ζ * G (z, ζ)) :
    ∃ c : E → ℂ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ c z ∧ F (z, 0) = c z * G (z, 0) := by
  obtain ⟨ε, η', ε0, -, w944821, h'⟩ := w648278 hU hG hw h one_pos
  obtain ⟨s, η, s0, s1, w512593, hη⟩ := w648278 hU hG hw h ε0
  refine ⟨fun z => (2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, s), (ζ - 0)⁻¹ * (F (z, ζ) / G (z, ζ)), ?_⟩
  filter_upwards [k ε ε0, isOpen_ball.mem_nhds (mem_ball_self (lt_min w512593 w944821))] with y w223984 y2
  have m := fun {z} (hz : z ∈ ball w (min η η')) => hη z (ball_subset_ball (min_le_left _ _) hz)
  have d := (w128225 hU hF hG s0 fun ζ k =>
    ⟨(m y2).1 ζ (sphere_subset_closedBall k), (m y2).2 ζ k⟩).const_mul (2 * Real.pi * I)⁻¹
  have u := hU.mem_nhds ((m y2).1 0 (mem_closedBall_self s0.le))
  have t : ContinuousAt (fun z : E => (z, (0 : ℂ))) y := by fun_prop
  refine ⟨d, w730933 ((hF.continuousOn.continuousAt u).comp'
    (f := fun z : E => (z, (0 : ℂ))) t)
    (d.continuousAt.mul ((hG.continuousOn.continuousAt u).comp' (f := fun z : E => (z, (0 : ℂ))) t))
    ((w223984.and_eventually (isOpen_ball.mem_nhds y2)).mono fun z hz => ?_)⟩
  obtain ⟨c, c1, c2⟩ := hz.1 fun ζ k =>
    (h' z (ball_subset_ball (min_le_right _ _) hz.2)).1 ζ (ball_subset_closedBall k)
  have := (c1.mono (closedBall_subset_ball s1)).circleIntegral_sub_inv_smul (mem_ball_self s0)
  rw [c2 0 (mem_ball_self ε0), Pi.mul_apply, circleIntegral.integral_congr s0.le (g := fun ζ =>
    (ζ - 0)⁻¹ • c ζ)
    fun ζ k => by
      simp only [c2 ζ (sphere_subset_ball s1 k), mul_div_cancel_right₀ _ ((m hz.2).2 ζ k),
        smul_eq_mul],
    this, smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero]

theorem w398632 {f ρ : ℂ →
    ℂ} {s C : ℝ} (hf : DifferentiableOn ℂ f (ball 0 s))
    (hρ : DifferentiableOn ℂ ρ (ball 0 s)) (h₀ : ρ 0 ≠ 0)
    (h : ∀ z ∈ ball (0 : ℂ) s, ρ z ≠ 0 → ‖f z‖ ≤ C * ‖ρ z‖) :
    ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ z ∈ ball (0 : ℂ) s, f z = c z * ρ z := by
  have fr := fun w hw => w648844 hρ
    (mem_ball_self (pos_of_mem_ball hw)) h₀ w hw
  refine w786598 isOpen_ball fr fun w hw => ?_
  have u := isOpen_ball.mem_nhds hw
  have ne := (hρ.analyticAt u).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    fun e => fr w hw (e.mono fun _ => not_not.2)
  have t := (eventually_nhdsWithin_iff.1 ne).and u
  have d := differentiableOn_update_limUnder_of_bddAbove (f := f / ρ) t
    ((hf.mono fun _ k => k.1.2).div (hρ.mono fun _ k => k.1.2) fun _ k => k.1.1 k.2) ⟨C, by
      rintro _ ⟨z, k, rfl⟩
      have := k.1.1 k.2
      simpa [div_le_iff₀ (norm_pos_iff.2 this)] using h z k.1.2 this⟩
  have e : ∀ᶠ z in 𝓝[≠] w, f z = Function.update (f / ρ) w (limUnder (𝓝[≠] w) (f / ρ)) z * ρ z := by
    filter_upwards [ne, self_mem_nhdsWithin] with z a b
    rw [Function.update_of_ne b, Pi.div_apply, div_mul_cancel₀ _ a]
  refine ⟨_, (d.eventually_differentiableAt t).and ?_⟩
  rw [← nhdsNE_sup_pure, eventually_sup]
  exact ⟨e, w730933 (hf.continuousOn.continuousAt u)
    ((d.continuousOn.continuousAt t).mul
    (hρ.continuousOn.continuousAt u)) (e.frequently.filter_mono nhdsWithin_le_nhds)⟩

theorem w903110 {V : Set E} (hV : IsOpen V) {f ρ : E →
    ℂ} {C : ℝ} (hf : DifferentiableOn ℂ f V)
    (hρ : DifferentiableOn ℂ ρ V) (h₀ : ∀ w ∈ V, ∃ᶠ z in 𝓝 w, ρ z ≠ 0)
    (h : ∀ z ∈ V, ρ z ≠ 0 → ‖f z‖ ≤ C * ‖ρ z‖) :
    ∃ c, DifferentiableOn ℂ c V ∧ ∀ z ∈ V, f z = c z * ρ z := by
  refine w786598 hV h₀ fun w hw => ?_
  obtain ⟨v, w573381⟩ := w254397 hV hw hρ (h₀ w hw)
  simpa using w453887 (U := (fun q : E × ℂ => q.1 + q.2 • v) ⁻¹' V)
    (hV.preimage (by fun_prop))
    (F := fun q => f (q.1 + q.2 • v)) (G := fun q => ρ (q.1 + q.2 • v))
    (hf.comp (by fun_prop) fun _ k => k) (hρ.comp (by fun_prop) fun _ k => k) (w := w) (by simpa)
    w573381 fun s _ => mem_of_superset (hV.mem_nhds hw) fun y hy => (h₀ y hy).mono fun z hz k =>
      w398632 (C := C) (hf.comp (by fun_prop) k) (hρ.comp (by
        fun_prop) k) (by simpa)
        fun ζ m => h _ (k ζ m)

end w403962.w730371

namespace w403962.w730371

open Filter Topology Metric Complex Polynomial

noncomputable def w868360 (φ : ℂ → ℂ) (r : ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  lsum fun k => LinearMap.id.smulRight (∮ ζ in C(0, r), ζ ^ k * φ ζ)

def w186033 (φ : ℂ → ℂ) (r : ℝ) (S : ℂ[X]) : Prop := ∀ T, w868360 φ r (S * T) = 0

variable {φ P B : ℂ → ℂ} {r : ℝ} {S : ℂ[X]} {w : ℂ}

theorem w192819 (hr : 0 < r) (h : ContinuousOn φ (sphere 0 r))
    (S : ℂ[X]) :
    w868360 φ r S = ∮ ζ in C(0, r), S.eval ζ * φ ζ := by
  induction S using Polynomial.induction_on' with
  | add S T a b =>
    simp only [map_add, a, b, eval_add, add_mul]
    exact (circleIntegral.integral_add
      ((S.continuous.continuousOn.mul h).circleIntegrable hr.le)
      ((T.continuous.continuousOn.mul h).circleIntegrable hr.le)).symm
  | monomial k a => simp [w868360, mul_assoc, circleIntegral.integral_const_mul]

theorem w710051 (h : ContinuousOn φ (sphere 0 r)) (hS : w186033 φ r S)
    (hw : w ∈ ball 0 r) (T : ℂ[X]) :
    ∮ ζ in C(0, r), (ζ - w)⁻¹ * (T.eval ζ * (S.eval ζ * φ ζ)) =
      T.eval w * ∮ ζ in C(0, r), (ζ - w)⁻¹ * (S.eval ζ * φ ζ) := by
  have hr := pos_of_mem_ball hw
  have ne : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w ≠ 0 := fun ζ k => sub_ne_zero.2 fun e =>
    (mem_ball.1 hw).ne (e ▸ k)
  obtain ⟨T', e⟩ := X_sub_C_dvd_sub_C_eval (a := w) (p := T)
  have a := circleIntegral.integral_add (f := fun ζ => (S * T').eval ζ * φ ζ)
    (g := fun ζ => T.eval w * ((ζ - w)⁻¹ * (S.eval ζ * φ ζ)))
    ((((S * T').continuous.continuousOn).mul h).circleIntegrable hr.le)
      ((continuousOn_const.mul ((ContinuousOn.inv₀ (by fun_prop) ne).mul
        (S.continuous.continuousOn.mul h))).circleIntegrable hr.le)
  rw [← w192819 hr h, hS, zero_add,
    circleIntegral.integral_const_mul] at a
  rw [← a]
  refine circleIntegral.integral_congr hr.le fun ζ k => ?_
  have := congrArg (eval ζ) e
  simp only [eval_sub, eval_mul, eval_C, eval_X] at this ⊢
  rw [eq_add_of_sub_eq this]
  field_simp [ne ζ k]

theorem w585274 {K : Set ℂ} (hK : IsCompact K)
    (hK' : IsConnected K) (hB : AnalyticOnNhd ℂ B K)
    (hw : w ∈ K) (h : B w ≠ 0) : ∃ (Q : ℂ[X]) (u : ℂ → ℂ), Q ≠ 0 ∧ (∀ z, Q.eval z = 0 → z ∈ K) ∧
      AnalyticOnNhd ℂ u K ∧ ∀ z ∈ K, u z ≠ 0 ∧ B z = Q.eval z * u z := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, ∀ z ∈ K, B z = 0 → z ∈ s :=
    ⟨(hK.finite_sdiff_of_mem_codiscreteWithin (hB.preimage_zero_mem_codiscreteWithin h hw hK')
      ).toFinset, fun z a b => by simp [a, b]⟩
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨1, B, one_ne_zero, by simp, hB, fun z a => ⟨fun b => by simpa using hs z a b,
      by simp⟩⟩
  | insert a s _ ih =>
    by_cases c : a ∈ K ∧ B a = 0
    swap
    · exact ih hB h fun z k k' => (Finset.mem_insert.1 (hs z k k')).resolve_left
        fun e => c (e ▸ ⟨k, k'⟩)
    obtain ⟨n, g, g1, g2, w731638⟩ := (hB a c.1).exists_eventuallyEq_pow_smul_nonzero_iff.2
      fun e => h (hB.eqOn_zero_of_preconnected_of_eventuallyEq_zero hK'.2 c.1 e hw)
    have e : ∀ z, B z = (z - a) ^ n * Function.update (fun z => B z / (z - a) ^ n) a (g a) z :=
      fun z => by
        rcases eq_or_ne z a with rfl | k
        · simpa using w731638.self_of_nhds
        · rw [Function.update_of_ne k, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 k))]
    obtain ⟨Q, u, w087246, w105579, w358612, w862949⟩ := ih (B := Function.update (fun z => B z / (z - a) ^ n) a (g a))
      (fun z k => by
        rcases eq_or_ne z a with rfl | k'
        · refine g1.congr (w731638.mono fun y hy => ?_)
          rcases eq_or_ne y z with rfl | k'
          · simp
          · rw [Function.update_of_ne k', hy, smul_eq_mul,
              mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 k'))]
        · exact ((hB z k).fun_div (g := fun z => (z - a) ^ n) (by
            fun_prop) (pow_ne_zero n (sub_ne_zero.2 k'))).congr
            ((eventually_ne_nhds k').mono fun y hy => by rw [Function.update_of_ne hy]))
      (right_ne_zero_of_mul (e w ▸ h)) fun z k k' =>
        (Finset.mem_insert.1 (hs z k (by rw [e, k', mul_zero]))).resolve_left
          fun t => g2 (by simpa [t] using k')
    refine ⟨(X - C a) ^ n * Q, u, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) w087246, fun z k => ?_,
      w358612, fun z k => ⟨(w862949 z k).1, by simp [e z, (w862949 z k).2, mul_assoc]⟩⟩
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at k
    exact k.elim (fun t => sub_eq_zero.1 (pow_eq_zero_iff'.1 t).1 ▸ c.1) (w105579 z)

theorem w097940 (hr : 0 < r) (hP : AnalyticOnNhd ℂ P (closedBall 0 r))
    (hB : AnalyticOnNhd ℂ B (closedBall 0 r)) (h : ∀ ζ ∈ sphere (0 : ℂ) r, B ζ ≠ 0) :
    (∃ Q ≠ 0, w186033 (P / B) r Q) ∧ ∀ S, w186033 (P / B) r S → P 0 * S.eval 0 =
      (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, r), (ζ - 0)⁻¹ * (S.eval ζ * P ζ / B ζ)) * B 0 ∧
      (S.Monic → (∀ S' : ℂ[X], S'.degree < S.degree → w186033 (P / B) r S' → S' = 0) →
        (∀ ζ, S.eval ζ = 0 → ‖ζ‖ ≤ r ∧ B ζ = 0) ∧ ∀ s ≤ r, ∀ a a' : ℂ → ℂ,
          DifferentiableOn ℂ a (ball 0 s) → DifferentiableOn ℂ a' (ball 0 s) →
          (∀ ζ ∈ ball (0 : ℂ) s, P ζ * a ζ = a' ζ * B ζ) →
          ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ ζ ∈ ball (0 : ℂ) s, a ζ = c ζ * S.eval ζ) := by
  have sp := sphere_subset_closedBall (x := (0 : ℂ)) (ε := r)
  have m : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
  obtain ⟨Q, u, w087246, w105579, w358612, w862949⟩ :=
    w585274 (isCompact_closedBall 0 r)
    ((convex_closedBall 0 r).isConnected ⟨_, sp m⟩) hB (sp m) (h _ m)
  have c := (hP.continuousOn.mono sp).div (hB.continuousOn.mono sp) h
  have d : ∀ T : ℂ[X], DifferentiableOn ℂ (fun ζ => T.eval ζ * P ζ / u ζ) (closedBall 0 r) :=
    fun T => (T.differentiableOn.mul hP.differentiableOn).div w358612.differentiableOn fun z k =>
      (w862949 z k).1
  have e : ∀ T : ℂ[X], ∀ ζ ∈ sphere (0 : ℂ) r, Q.eval ζ * (T.eval ζ * (P / B) ζ) =
      T.eval ζ * P ζ / u ζ := fun T ζ k => by
    have := h ζ k
    rw [Pi.div_apply, (w862949 ζ (sp k)).2] at *
    field_simp [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  have hQ : w186033 (P / B) r Q := fun T => by
    rw [w192819 hr c, circleIntegral.integral_congr hr.le (g := fun ζ =>
      T.eval ζ * P ζ / u ζ)
      fun ζ k => by simp only [← e T ζ k, eval_mul, mul_assoc]]
    exact (DifferentiableOn.diffContOnCl (by rw [closure_ball _ hr.ne']; exact d T)
      ).circleIntegral_eq_zero hr.le
  refine ⟨⟨Q, w087246, hQ⟩, fun S hS => ?_⟩
  let H := fun w => (2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, r), (ζ - w)⁻¹ * (S.eval ζ * (P / B) ζ)
  have k : ∀ w ∈ ball (0 : ℂ) r, S.eval w * P w = H w * B w := fun w hw => by
    have := w710051 c hS hw Q
    rw [circleIntegral.integral_congr hr.le (g := fun ζ => (ζ - w)⁻¹ • (S.eval ζ * P ζ / u ζ))
      fun ζ k => by
        simp only [← e S ζ k, smul_eq_mul], (d S).circleIntegral_sub_inv_smul hw, smul_eq_mul,
      ← eq_inv_mul_iff_mul_eq₀ two_pi_I_ne_zero,
        div_eq_iff (w862949 w (ball_subset_closedBall hw)).1] at this
    rw [this, (w862949 w (ball_subset_closedBall hw)).2]
    ring
  refine ⟨by simpa only [mul_comm (P 0), mul_div_assoc, H,
    Pi.div_apply] using k 0 (mem_ball_self hr), fun S1 min => ?_⟩
  have w269440 : S ∣ Q :=
    (modByMonic_eq_zero_iff_dvd S1).1 (min _ (degree_modByMonic_lt _ S1) fun T => by
    rw [modByMonic_eq_sub_mul_div, sub_mul, map_sub, hQ, mul_assoc, hS, sub_zero])
  have w022064 : ∀ ζ, S.eval ζ = 0 → Q.eval ζ = 0 := fun ζ t => eval_eq_zero_of_dvd_of_eval_eq_zero w269440 t
  refine ⟨fun ζ t => ⟨mem_closedBall_zero_iff.1 (w105579 _ (w022064 ζ t)),
    by rw [(w862949 _ (w105579 _ (w022064 ζ t))).2, w022064 ζ t, zero_mul]⟩, fun s sr a a' ha ha' w986238 => ?_⟩
  have fr : ∀ T : ℂ[X], T ≠ 0 → ∀ w, ∀ᶠ z in 𝓝[≠] w, T.eval z ≠ 0 := fun T t w =>
    mem_of_superset (nhdsNE_le_cofinite w (finite_setOfPred_isRoot t).compl_mem_cofinite) fun _ k =>
      k
  refine w786598 isOpen_ball (fun w _ =>
    (fr S S1.ne_zero w).frequently.filter_mono
    nhdsWithin_le_nhds) fun w hw => ?_
  have o := isOpen_ball.mem_nhds hw
  have hw' := ball_subset_ball sr hw
  by_cases t : S.eval w = 0
  swap
  · refine ⟨fun z => a z / S.eval z, ?_⟩
    filter_upwards [ha.eventually_differentiableAt o, S.continuous.continuousAt.eventually_ne t]
      with z w617143 w020316
    exact ⟨w617143.div S.differentiableAt w020316, (div_mul_cancel₀ _ w020316).symm⟩
  have H0 : H w ≠ 0 := fun z => by
    have e := mul_divByMonic_eq_iff_isRoot.2 t
    refine S1.ne_zero (e.symm.trans (mul_eq_zero_of_right _
      (min _ (degree_divByMonic_lt S (X - C w) S1.ne_zero (by simp)) fun T => ?_)))
    have := w710051 c hS hw' T
    rw [(mul_eq_zero.1 z).resolve_left (inv_ne_zero two_pi_I_ne_zero), mul_zero] at this
    rw [w192819 hr c]
    refine (circleIntegral.integral_congr hr.le fun ζ k => ?_).trans this
    have ne : ζ - w ≠ 0 := sub_ne_zero.2 fun e => (mem_ball.1 hw').ne (e ▸ k)
    have := congrArg (eval ζ) e
    simp only [eval_sub, eval_mul, eval_C, eval_X] at this ⊢
    rw [← this]
    field_simp
  have w797778 : DifferentiableOn ℂ H (ball 0 r) := by
    lift r to NNReal using hr.le
    simpa only [eball_coe, smul_eq_mul, Pi.mul_apply] using (hasFPowerSeriesOn_cauchy_integral
      ((S.continuous.continuousOn.mul c).circleIntegrable hr.le) hr).differentiableOn
  have o' := isOpen_ball.mem_nhds hw'
  have h1 := (w797778.continuousOn.continuousAt o').eventually_ne H0
  have h2 : ∀ᶠ z in 𝓝[≠] w, a z = a' z / H z * S.eval z := by
    filter_upwards [fr Q w087246 w, nhdsWithin_le_nhds (h1.and o)] with z w617143 w020316
    have w209388 := ball_subset_ball sr w020316.2
    have w574720 := w862949 z (ball_subset_closedBall w209388)
    rw [div_mul_eq_mul_div, eq_div_iff w020316.1]
    refine mul_right_cancel₀ (w574720.2 ▸ mul_ne_zero w617143 w574720.1 : B z ≠ 0) ?_
    linear_combination S.eval z * w986238 z w020316.2 - a z * k z w209388
  have h3 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (fun z => a' z / H z) z := by
    filter_upwards [ha'.eventually_differentiableAt o, w797778.eventually_differentiableAt o', h1]
      with z w617143 w020316 w209388 using w617143.div w020316 w209388
  refine ⟨_, h3.and ?_⟩
  rw [← nhdsNE_sup_pure, eventually_sup]
  exact ⟨h2, w730933 (ha.continuousOn.continuousAt o)
    (h3.self_of_nhds.continuousAt.mul
    S.continuous.continuousAt) (h2.frequently.filter_mono nhdsWithin_le_nhds)⟩

theorem w516017 {d : ℕ} (c : Fin d → ℂ) (T : ℂ[X]) :
    w868360 φ r ((∑ i, C (c i) * X ^ i.1) * T) = ∑ i,
      w868360 φ r (X ^ i.1 * T) * c i := by
  simp only [Finset.sum_mul, map_sum, ← smul_eq_C_mul, smul_mul_assoc, map_smul,
    smul_eq_mul, mul_comm (c _)]

theorem w925823 {d : ℕ} (h : S.degree < d) :
    S = ∑ i : Fin d, C (S.coeff i) * X ^ i.1 :=
  S.sum_C_mul_X_pow_eq.symm.trans (sum_fin (fun i a => C a * X ^ i) (by simp) h).symm

theorem w551834 {d : ℕ} (h : ∀ S : ℂ[X], S.degree < d → w186033 φ r S →
    S = 0) : ∃ T : Fin d → ℂ[X],
    (Matrix.of fun a (i : Fin d) => w868360 φ r (X ^ i.1 * T a)).det ≠ 0 := by
  let L : ℂ[X] →ₗ[ℂ] Fin d → ℂ := .pi fun i => w868360 φ r ∘ₗ LinearMap.mulLeft ℂ (X ^ i.1)
  have : Function.Surjective L := LinearMap.range_eq_top.1 (by_contra fun k => by
    obtain ⟨f, w085608, f1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    have := h _ (degree_sum_fin_lt fun i => f fun j => if i = j then 1 else 0) fun T =>
      (w516017 _ T).trans ((f.pi_apply_eq_sum_univ (L T)).symm.trans (f1 ⟨T, rfl⟩))
    refine w085608 (LinearMap.ext fun v => (f.pi_apply_eq_sum_univ v).trans
      (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_))
    simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) this)
  choose T hT using fun a => this ((1 : Matrix (Fin d) (Fin d) ℂ) a)
  exact ⟨T, (congrArg Matrix.det (funext hT)).trans_ne (by simp)⟩

theorem w630964 {d : ℕ} {T : Fin d → ℂ[X]}
    (h : (Matrix.of fun a (i : Fin d) => w868360 φ r (X ^ i.1 * T a)).det ≠ 0) (S : ℂ[X])
    (h₁ : S.degree < d) (h₂ : w186033 φ r S) : S = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i => S.coeff i)
    (funext fun a =>
      (w516017 _ _).symm.trans (w925823 h₁ ▸ h₂ _))
  rw [w925823 h₁]
  exact Finset.sum_eq_zero fun i _ => by rw [congrFun this i]; simp

theorem w304404 {d : ℕ} {T : Fin d → ℂ[X]}
    (h : (Matrix.of fun a (i : Fin d) => w868360 φ r (X ^ i.1 * T a)).det ≠ 0) (h₀ : S ≠ 0)
    (h₁ : S.degree < (d + 1 : ℕ)) (h₂ : w186033 φ r S) {c : Fin d → ℂ}
    (hc : ∀ i, (Matrix.of fun a (i : Fin d) => w868360 φ r (X ^ i.1 * T a)).cramer
      (fun a => -w868360 φ r (X ^ d * T a)) i =
        c i * (Matrix.of fun a (i : Fin d) => w868360 φ r (X ^ i.1 * T a)).det) :
    w186033 φ r (X ^ d + ∑ i, C (c i) * X ^ i.1) := by
  have e := w925823 h₁
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.val_castSucc, Fin.val_last] at e
  have l : S.coeff d ≠ 0 := fun z => h₀ (w630964 h S
    (by rw [e, z, C_0, zero_mul, add_zero]; exact degree_sum_fin_lt _) h₂)
  have m := Matrix.mulVec_cramer (Matrix.of fun a (i : Fin d) =>
    w868360 φ r (X ^ i.1 * T a))
    fun a => -w868360 φ r (X ^ d * T a)
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i => S.coeff i - S.coeff d * c i)
    (funext fun a => mul_left_cancel₀ h (by
      have k := h₂ (T a)
      have m := congrFun m a
      rw [e, add_mul, map_add, w516017, mul_assoc, ← smul_eq_C_mul, map_smul,
        smul_eq_mul] at k
      simp only [Matrix.mulVec, dotProduct, hc, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
        mul_right_comm _ (S.coeff d)] at m ⊢
      linear_combination (Matrix.of fun a (i : Fin d) =>
        w868360 φ r (X ^ i.1 * T a)).det * k -
        S.coeff d * m))
  intro U
  refine mul_left_cancel₀ l ?_
  rw [mul_zero, ← h₂ U, ← smul_eq_mul, ← map_smul, ← smul_mul_assoc, smul_eq_C_mul, mul_add,
    add_comm, Finset.mul_sum]
  conv_rhs => rw [e]
  simp only [← mul_assoc, ← C_mul, fun i => sub_eq_zero.1 (congrFun this i)]

end w403962.w730371
