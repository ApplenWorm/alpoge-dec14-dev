import P.M73602

namespace w239205.T

open Filter Topology Metric Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem w600194 {f g : E → ℂ} {w : E} (hf : ContinuousAt f w) (hg : ContinuousAt g w)
    (h : ∃ᶠ z in 𝓝 w, f z = g z) : f w = g w := tendsto_nhds_unique_of_frequently_eq hf hg h

theorem w010580 {V : Set E} (hV : IsOpen V) {a q : E → ℂ} (hq : ∀ w ∈ V, ∃ᶠ z in 𝓝 w, q z ≠ 0)
    (h : ∀ w ∈ V, ∃ c : E → ℂ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ c z ∧ a z = c z * q z) :
    ∃ c, DifferentiableOn ℂ c V ∧ ∀ z ∈ V, a z = c z * q z := by
  choose! c hc using h
  refine ⟨fun z => c z z, fun w hw => ?_, fun z hz => (hc z hz).self_of_nhds.2⟩
  refine ((hc w hw).self_of_nhds.1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hc w hw).eventually_nhds, hV.mem_nhds hw] with z h1 h2
  exact w600194 (hc z h2).self_of_nhds.1.continuousAt h1.self_of_nhds.1.continuousAt
    (((hq z h2).and_eventually (h1.and (hc z h2))).mono fun y k =>
      mul_right_cancel₀ k.1 (k.2.2.2.symm.trans k.2.1.2))

variable [FiniteDimensional ℂ E]

theorem w988599 {x y : E} {η : ℝ} {f : E → ℂ} (hf : DifferentiableOn ℂ f (ball x η))
    (hy : y ∈ ball x η) (h : f y ≠ 0) : ∀ w ∈ ball x η, ∃ᶠ z in 𝓝 w, f z ≠ 0 := fun _ hw e =>
  h ((w188292.w513605 isOpen_ball hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x η).isPreconnected hw (e.mono fun _ => not_not.1) hy)

omit [FiniteDimensional ℂ E] in
theorem w879385 {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) {b : E → ℂ}
    (hb : DifferentiableOn ℂ b V) (h0 : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ v : E, ∃ᶠ ζ : ℂ in 𝓝 0, b (x + ζ • v) ≠ 0 := by
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨y, w253539, w223984⟩ := (h0.and_eventually (ball_mem_nhds x (half_pos ε0))).exists
  refine ⟨y - x, w988599 (x := 0) (y := 1) (η := 2) (f := fun ζ => b (x + ζ • (y - x)))
    (hb.comp (by fun_prop) fun ζ hζ => hε ?_) (by simp) (by simpa using w253539) 0 (by simp)⟩
  rw [dist_eq_norm] at w223984
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
  nlinarith [mem_ball_zero_iff.1 hζ, norm_nonneg ζ, norm_nonneg (y - x)]

theorem w459634 {U : Set (E × ℂ)} (hU : IsOpen U) {F : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {w : E} {r : ℝ} (hr : 0 ≤ r) (h : ∀ ζ ∈ sphere (0 : ℂ) r, (w, ζ) ∈ U) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(0, r), F (z, ζ)) w := by
  have := FiniteDimensional.proper ℂ E
  have c := (w188292.w513605 hU hF).fderiv.continuousOn
  obtain ⟨η, w512593, hη⟩ := nhds_basis_closedBall.mem_iff.1 ((isCompact_sphere (0 : ℂ) r
    ).eventually_forall_of_forall_eventually (x₀ := w) (P := fun z ζ => (z, ζ) ∈ U)
      fun ζ hζ => hU.mem_nhds (h ζ hζ))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall w η).prod (isCompact_sphere (0 : ℂ) r)
    ).exists_bound_of_continuousOn (c.mono fun q hq => hη hq.1 _ hq.2)
  have m := circleMap_mem_sphere 0 hr
  have k : ∀ z ∈ closedBall w η, Continuous fun θ => deriv (circleMap 0 r) θ • F (z, circleMap 0 r θ) :=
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
  · rw [norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left (((fderiv ℂ F _).opNorm_comp_le _).trans ?_) hr
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ..)).trans
      (hM (z, _) ⟨hz, m θ⟩)
  · exact ((hF.differentiableAt (hU.mem_nhds (hη hz _ (m θ)))).hasFDerivAt.comp
      (f := fun e => (e, circleMap 0 r θ)) z (hasFDerivAt_prodMk_left z _)).const_smul
      (deriv (circleMap 0 r) θ)

omit [FiniteDimensional ℂ E] in
theorem w743608 {U : Set (E × ℂ)} (hU : IsOpen U) {G : E × ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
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

theorem w885760 {U : Set (E × ℂ)} (hU : IsOpen U) {F G : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {w : E} {s : ℝ} (hs : 0 < s)
    (h : ∀ ζ ∈ sphere (0 : ℂ) s, (w, ζ) ∈ U ∧ G (w, ζ) ≠ 0) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(0, s), (ζ - 0)⁻¹ * (F (z, ζ) / G (z, ζ))) w :=
  w459634 (U := {q | q ∈ U ∧ G q ≠ 0} ∩ {q | q.2 ≠ 0}) (F := fun q => (q.2 - 0)⁻¹ * (F q / G q))
    ((hG.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).inter
      (isOpen_ne_fun continuous_snd continuous_const))
    ((DifferentiableOn.inv (by fun_prop) fun q k => by simpa using k.2).mul
      (by
      simp only [div_eq_mul_inv]
      exact (hF.mono fun _ k => k.1.1).mul ((hG.mono fun _ k => k.1.1).inv fun _ k => k.1.2))) hs.le
    fun ζ k => ⟨h ζ k, ne_of_mem_sphere k hs.ne'⟩

theorem w140716 {U : Set (E × ℂ)} (hU : IsOpen U) {F G : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) {w : E} (hw : (w, 0) ∈ U) (h : ∃ᶠ ζ in 𝓝 0, G (w, ζ) ≠ 0)
    (k : ∀ s > 0, ∀ᶠ y in 𝓝 w, ∃ᶠ z in 𝓝 y, (∀ ζ ∈ ball (0 : ℂ) s, (z, ζ) ∈ U) →
      ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ ζ ∈ ball (0 : ℂ) s, F (z, ζ) = c ζ * G (z, ζ)) :
    ∃ c : E → ℂ, ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ c z ∧ F (z, 0) = c z * G (z, 0) := by
  obtain ⟨ε, η', ε0, -, w944821, h'⟩ := w743608 hU hG hw h one_pos
  obtain ⟨s, η, s0, s1, w512593, hη⟩ := w743608 hU hG hw h ε0
  refine ⟨fun z => (2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, s), (ζ - 0)⁻¹ * (F (z, ζ) / G (z, ζ)), ?_⟩
  filter_upwards [k ε ε0, isOpen_ball.mem_nhds (mem_ball_self (lt_min w512593 w944821))] with y w223984 y2
  have m := fun {z} (hz : z ∈ ball w (min η η')) => hη z (ball_subset_ball (min_le_left _ _) hz)
  have d := (w885760 hU hF hG s0 fun ζ k =>
    ⟨(m y2).1 ζ (sphere_subset_closedBall k), (m y2).2 ζ k⟩).const_mul (2 * Real.pi * I)⁻¹
  have u := hU.mem_nhds ((m y2).1 0 (mem_closedBall_self s0.le))
  have t : ContinuousAt (fun z : E => (z, (0 : ℂ))) y := by fun_prop
  refine ⟨d, w600194 ((hF.continuousOn.continuousAt u).comp' (f := fun z : E => (z, (0 : ℂ))) t)
    (d.continuousAt.mul ((hG.continuousOn.continuousAt u).comp' (f := fun z : E => (z, (0 : ℂ))) t))
    ((w223984.and_eventually (isOpen_ball.mem_nhds y2)).mono fun z hz => ?_)⟩
  obtain ⟨c, c1, c2⟩ := hz.1 fun ζ k =>
    (h' z (ball_subset_ball (min_le_right _ _) hz.2)).1 ζ (ball_subset_closedBall k)
  have := (c1.mono (closedBall_subset_ball s1)).circleIntegral_sub_inv_smul (mem_ball_self s0)
  rw [c2 0 (mem_ball_self ε0), Pi.mul_apply, circleIntegral.integral_congr s0.le (g := fun ζ => (ζ - 0)⁻¹ • c ζ)
    fun ζ k => by
      simp only [c2 ζ (sphere_subset_ball s1 k), mul_div_cancel_right₀ _ ((m hz.2).2 ζ k), smul_eq_mul],
    this, smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero]

theorem w542760 {f ρ : ℂ → ℂ} {s C : ℝ} (hf : DifferentiableOn ℂ f (ball 0 s))
    (hρ : DifferentiableOn ℂ ρ (ball 0 s)) (h₀ : ρ 0 ≠ 0)
    (h : ∀ z ∈ ball (0 : ℂ) s, ρ z ≠ 0 → ‖f z‖ ≤ C * ‖ρ z‖) :
    ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ z ∈ ball (0 : ℂ) s, f z = c z * ρ z := by
  have fr := fun w hw => w988599 hρ (mem_ball_self (pos_of_mem_ball hw)) h₀ w hw
  refine w010580 isOpen_ball fr fun w hw => ?_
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
  exact ⟨e, w600194 (hf.continuousOn.continuousAt u) ((d.continuousOn.continuousAt t).mul
    (hρ.continuousOn.continuousAt u)) (e.frequently.filter_mono nhdsWithin_le_nhds)⟩

theorem w457942 {V : Set E} (hV : IsOpen V) {f ρ : E → ℂ} {C : ℝ} (hf : DifferentiableOn ℂ f V)
    (hρ : DifferentiableOn ℂ ρ V) (h₀ : ∀ w ∈ V, ∃ᶠ z in 𝓝 w, ρ z ≠ 0)
    (h : ∀ z ∈ V, ρ z ≠ 0 → ‖f z‖ ≤ C * ‖ρ z‖) :
    ∃ c, DifferentiableOn ℂ c V ∧ ∀ z ∈ V, f z = c z * ρ z := by
  refine w010580 hV h₀ fun w hw => ?_
  obtain ⟨v, w573381⟩ := w879385 hV hw hρ (h₀ w hw)
  simpa using w140716 (U := (fun q : E × ℂ => q.1 + q.2 • v) ⁻¹' V) (hV.preimage (by fun_prop))
    (F := fun q => f (q.1 + q.2 • v)) (G := fun q => ρ (q.1 + q.2 • v))
    (hf.comp (by fun_prop) fun _ k => k) (hρ.comp (by fun_prop) fun _ k => k) (w := w) (by simpa)
    w573381 fun s _ => mem_of_superset (hV.mem_nhds hw) fun y hy => (h₀ y hy).mono fun z hz k =>
      w542760 (C := C) (hf.comp (by fun_prop) k) (hρ.comp (by fun_prop) k) (by simpa)
        fun ζ m => h _ (k ζ m)

end w239205.T
