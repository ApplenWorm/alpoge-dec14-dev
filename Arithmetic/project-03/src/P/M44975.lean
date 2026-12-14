import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M81982

namespace w309431.B.G

open Filter Topology Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {a : E} {q q' : E → ℂ}

theorem w659916 (h : AnalyticAt ℂ q a) (n : ∃ᶠ z in 𝓝 a, q z ≠ 0) :
    ∀ᶠ w in 𝓝 a, ∃ᶠ z in 𝓝 w, q z ≠ 0 := by
  obtain ⟨r, r₀, b⟩ := h.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds a r₀] with w m
  by_contra c
  obtain ⟨z, x, y⟩ := (n.and_eventually (ball_mem_nhds a r₀)).exists
  exact x (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected m
    ((not_frequently.1 c).mono fun _ => not_not.1) y)

theorem w679348 (h : AnalyticAt ℂ q a) (h' : AnalyticAt ℂ q' a) (n : ∃ᶠ z in 𝓝 a, q z ≠ 0)
    (n' : ∃ᶠ z in 𝓝 a, q' z ≠ 0) : ∃ᶠ z in 𝓝 a, q z * q' z ≠ 0 := fun c => by
  obtain ⟨w, x, y, z, t⟩ := (n.and_eventually (h.eventually_analyticAt.and
    ((w659916 h' n').and c.eventually_nhds))).exists
  obtain ⟨u, i, j, k⟩ := (z.and_eventually ((y.continuousAt.eventually_ne x).and t)).exists
  exact k (mul_ne_zero j i)

theorem w707843 (h : ∀ a, AnalyticAt ℂ q a) (h' : ∀ a, AnalyticAt ℂ q' a) : w297251 fun z => q z / q' z := fun a => by
  by_cases c : ∀ z, q' z = 0
  · exact ⟨0, 1, analyticAt_const, analyticAt_const, .of_forall fun _ => one_ne_zero,
      .of_forall fun z _ => by simp [c]⟩
  · refine ⟨q, q', h a, h' a, fun e => c fun z => ?_, .of_forall fun z n => (mul_div_cancel₀ _ n).symm⟩
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := .univ) (fun x _ => h' x)
      isPreconnected_univ trivial (e.mono fun _ => not_not.1) trivial

theorem w630824 {κ : Type} [Fintype κ] {F : E → κ → ℂ} (h : ∀ j, w297251 (F · j)) (a : E) :
    ∃ (p : E → κ → ℂ) (q : E → ℂ), AnalyticAt ℂ p a ∧ AnalyticAt ℂ q a ∧
      (∃ᶠ z in 𝓝 a, q z ≠ 0) ∧ ∀ᶠ z in 𝓝 a, q z ≠ 0 → p z = q z • F z := by
  classical
  choose p q a₁ a₂ a₃ a₄ using fun j => h j a
  have k (s : Finset κ) : AnalyticAt ℂ (fun z => ∏ j ∈ s, q j z) a ∧ ∃ᶠ z in 𝓝 a, ∏ j ∈ s, q j z ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using analyticAt_const, .of_forall (by simp)⟩
    | insert j s m i =>
      simp only [Finset.prod_insert m]
      exact ⟨(a₂ j).mul i.1, w679348 (a₂ j) i.1 (a₃ j) i.2⟩
  refine ⟨fun z j => p j z * ∏ l ∈ Finset.univ.erase j, q l z, _,
    analyticAt_pi_iff.2 fun j => (a₁ j).mul (k _).1, (k .univ).1, (k _).2, ?_⟩
  filter_upwards [eventually_all.2 a₄] with z e n
  funext j
  rw [e j (Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)), Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_right_comm]

theorem w146405 (h : AnalyticAt ℂ q a) (n : ∃ᶠ z in 𝓝 a, q z ≠ 0) {U : Set E} (u : U ∈ 𝓝 a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 a, ∀ (G : E → ℂ) (D : ℕ) (b : ℝ), AnalyticOnNhd ℂ G U →
      (∀ z ∈ U, q z ≠ 0 → ‖q z‖ ^ D * ‖G z‖ ≤ b) → δ ^ D * ‖G w‖ ≤ b := by
  obtain ⟨r, r₀, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually_analyticAt.and u)
  obtain ⟨z, x, y⟩ := (n.and_eventually (ball_mem_nhds a r₀)).exists
  obtain ⟨d, rfl⟩ : ∃ d, z = a + d := ⟨z - a, by simp⟩
  have l (w : E) (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => w + s • d) s := by fun_prop
  have m (s : ℂ) (e : ‖s‖ ≤ 1) : a + s • d ∈ ball a r := by
    rw [add_mem_ball_iff_norm]
    rw [dist_self_add_left] at y
    exact (norm_smul_le s d).trans_lt ((mul_le_of_le_one_left (norm_nonneg d) e).trans_lt y)
  have g : AnalyticOnNhd ℂ (fun s : ℂ => q (a + s • d)) (closedBall 0 1) := fun s e =>
    (b _ (m s (by simpa using e))).1.comp_of_eq (l a s) rfl
  obtain c | c := (g 0 (by simp)).eventually_eq_zero_or_eventually_ne_zero
  · have := g.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
      (by simp) c (show (1 : ℂ) ∈ _ by simp)
    exact (x (by simpa using this)).elim
  obtain ⟨ε, ε₀, c⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 c)
  obtain ⟨ρ, ρ₀, ρ₁⟩ := exists_between (lt_min ε₀ one_pos)
  rw [lt_min_iff] at ρ₁
  have sub : closedBall (0 : ℂ) ρ ⊆ closedBall 0 1 := closedBall_subset_closedBall ρ₁.2.le
  obtain ⟨δ, δ₀, e⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_forall_le'
    (g.continuousOn.norm.mono (sphere_subset_closedBall.trans sub)) fun s o => norm_pos_iff.2
      (c s (sphere_subset_ball ρ₁.1 o) (ne_of_mem_sphere o ρ₀.ne'))
  have w130284 : Continuous fun t : E × ℂ => t.1 + t.2 • d := by fun_prop
  have v₁ := (isCompact_closedBall (0 : ℂ) ρ).eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun w s => w + s • d ∈ ball a r) fun s o =>
      w130284.continuousAt.eventually_mem (isOpen_ball.mem_nhds (m s (by simpa using sub o)))
  have v₂ := (isCompact_sphere (0 : ℂ) ρ).eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun w s => δ / 2 < ‖q (w + s • d)‖) fun s o =>
      continuousAt_const.eventually_lt (ContinuousAt.comp (f := fun t : E × ℂ => t.1 + t.2 • d)
        (b _ (m s (by simpa using sub (sphere_subset_closedBall o)))).1.continuousAt
          w130284.continuousAt).norm ((half_lt_self δ₀).trans_le (e s o))
  refine ⟨δ / 2, half_pos δ₀, ?_⟩
  filter_upwards [v₁, v₂] with w w₁ w₂ G D β hG hb
  have p := pow_pos (half_pos δ₀) D
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun s : ℂ => G (w + s • d))
    (C := β / (δ / 2) ^ D) (z := 0) (isBounded_ball (x := 0) (r := ρ))
    (DifferentiableOn.diffContOnCl fun s o => ((hG _ (b _ (w₁ s (closure_ball_subset_closedBall o))).2).comp_of_eq
      (l w s) rfl).differentiableAt.differentiableWithinAt)
    (fun s o => by
      replace o := frontier_ball_subset_sphere o
      have t := w₂ s o
      rw [le_div_iff₀' p]
      refine le_trans ?_ (hb _ (b _ (w₁ s (sphere_subset_closedBall o))).2
        (norm_pos_iff.1 ((half_pos δ₀).trans t)))
      gcongr) (subset_closure (mem_ball_self ρ₀))
  rwa [zero_smul, add_zero, le_div_iff₀' p] at this

end w309431.B.G
