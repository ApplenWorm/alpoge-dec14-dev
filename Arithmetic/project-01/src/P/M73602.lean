import P.M11525

namespace w239205.T.w188292

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem w513605 {V : Set E} (hV : IsOpen V) {g : E → ℂ} (h : DifferentiableOn ℂ g V) :
    AnalyticOnNhd ℂ g V := w242173.K.w823796 hV h.continuousOn fun u hu _ =>
  DifferentiableAt.comp (g := g) _ (by simpa using h.differentiableAt (hV.mem_nhds hu)) (by fun_prop)

theorem w626286 {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) {b : E → ℂ}
    (hb : DifferentiableOn ℂ b V) (h0 : ∃ᶠ z in 𝓝 x, b z ≠ 0) : ∃ K N : Set E, IsCompact K ∧ N ∈ 𝓝 x ∧
      (∀ w ∈ K, w ∈ V ∧ b w ≠ 0) ∧ ∀ g : E → ℂ, DifferentiableOn ℂ g V → ∀ z ∈ N, ∃ w ∈ K, ‖g z‖ ≤ ‖g w‖ := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨y, w253539, w223984⟩ := (h0.and_eventually (ball_mem_nhds x ε0)).exists
  let L : E → ℂ → E := fun z ζ => z + ζ • (y - x)
  have w809109 : Continuous fun q : E × ℂ => L q.1 q.2 := by fun_prop
  have m : ∀ ζ ∈ closedBall (0 : ℂ) 1, L x ζ ∈ ball x ε := fun ζ hζ => by
    rw [dist_eq_norm] at w223984
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hζ)).trans_lt w223984
  have w464246 : AnalyticOnNhd ℂ (fun ζ => b (L x ζ)) (L x ⁻¹' ball x ε) :=
    (hb.comp (f := L x) (s := L x ⁻¹' ball x ε) (by fun_prop) fun ζ hζ => hε hζ).analyticOnNhd
      (isOpen_ball.preimage (by fun_prop))
  have ne := (w464246 0 (m 0 (by simp))).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
    w253539 (by
      simpa [L] using (w464246.mono m).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one) e
        (show (1 : ℂ) ∈ closedBall 0 1 by simp))
  obtain ⟨ρ, w873201, hρ⟩ := Metric.mem_nhdsWithin_iff.1 ne
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r ≤ 1 :=
    ⟨min (ρ / 2) 1, by positivity, (min_le_left _ _).trans_lt (half_lt_self w873201), min_le_right _ _⟩
  have o : IsOpen {w | w ∈ V ∧ b w ≠ 0} :=
    hb.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have e1 := (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun z ζ => L z ζ ∈ V) fun ζ hζ => w809109.continuousAt.eventually
      (hV.mem_nhds (hε (m ζ (closedBall_subset_closedBall r2 hζ))))
  have e2 := (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun z ζ => L z ζ ∈ V ∧ b (L z ζ) ≠ 0) fun ζ hζ => (w809109.tendsto (x, ζ)).eventually
      (p := fun w => w ∈ V ∧ b w ≠ 0) (o.mem_nhds ⟨hε (m ζ (closedBall_subset_closedBall r2
        (sphere_subset_closedBall hζ))),
        (hρ ⟨sphere_subset_ball r1 hζ, ne_of_mem_sphere hζ w575353.ne'⟩ :)⟩)
  obtain ⟨η, w512593, hη⟩ := nhds_basis_closedBall.mem_iff.1 (e1.and e2)
  refine ⟨_, _, ((isCompact_closedBall x η).prod (isCompact_sphere (0 : ℂ) r)).image w809109,
    closedBall_mem_nhds x w512593, ?_, fun g hg z hz => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hη hq.1).2 _ hq.2
  obtain ⟨ζ, w650935, w848322⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := fun ζ => g (L z ζ))
    (isBounded_ball (x := 0) (r := r)) ⟨0, mem_ball_self w575353⟩ (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ w575353.ne']
      exact hg.comp (by fun_prop) (hη hz).1))
  rw [frontier_ball _ w575353.ne'] at w650935
  exact ⟨_, ⟨(z, ζ), ⟨hz, w650935⟩, rfl⟩, by simpa [L] using w848322 (subset_closure (mem_ball_self w575353))⟩

variable {A D : Set E} {Λ : Set E} {τ y : E → Fin 2 → ℂ}
end w239205.T.w188292
