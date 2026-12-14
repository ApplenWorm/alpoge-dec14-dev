import P.M48262
set_option autoImplicit false
noncomputable section
namespace w581521.G.w235710
open Filter Topology Metric

theorem w064944 : v974339 := by
  intro ι _ F v h
  obtain ⟨K, t, ht, hK⟩ := (h.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨ρ, w873201, hρ⟩ := nhds_basis_closedBall.eventually_iff.1 ((h.eventually_analyticAt.and ht).and
    (h.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one ‖F v‖)))
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ (‖F v‖ + 1) * r ≤ ρ ∧ K * r ≤ 1 / 2 := by
    refine ⟨min (ρ / (‖F v‖ + 1)) (1 / 2 / (K + 1)), by positivity, (le_div_iff₀' (by positivity)).1 (min_le_left _ _), ?_⟩
    exact le_trans (by gcongr; exact (lt_add_one _).le) ((le_div_iff₀' (by positivity)).1 (min_le_right _ _))
  have mv : ∀ (f f' : ℂ → ι → ℂ) (C : ℝ), (∀ s ∈ ball (0 : ℂ) r, HasDerivAt f (f' s) s ∧ ‖f' s‖ ≤ C) →
      ∀ s ∈ ball (0 : ℂ) r, ‖f s - f 0‖ ≤ C * r := fun f f' C a s hs =>
    ((convex_ball 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (a x hx).1.hasDerivWithinAt)
      (fun x hx => (a x hx).2) (mem_ball_self w575353) hs).trans
      (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hs).le ((norm_nonneg _).trans (a s hs).2))
  let S := {β : ℂ → ι → ℂ // β 0 = v ∧ ∀ s ∈ ball (0 : ℂ) r, DifferentiableAt ℂ β s ∧ β s ∈ closedBall v ρ}
  have step : ∀ β : S, ∃ γ : S, ∀ s ∈ ball (0 : ℂ) r, HasDerivAt γ.1 (F (β.1 s)) s := fun β => by
    obtain ⟨γ, a, b⟩ := (DifferentiableOn.isExactOn_ball (f := fun s => F (β.1 s)) (c := 0) (r := r) fun s hs =>
      ((hρ (β.2.2 s hs).2).1.1.differentiableAt.comp s (β.2.2 s hs).1).differentiableWithinAt).with_val_at 0 v
    refine ⟨⟨γ, a, fun s hs => ⟨(b s hs).differentiableAt, ?_⟩⟩, b⟩
    rw [mem_closedBall_iff_norm, ← a]
    exact (mv γ _ _ (fun x hx => ⟨b x hx, (hρ (β.2.2 x hx).2).2.le⟩) s hs).trans r1
  choose T hT using step
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → S, ∀ n, β (n + 1) = T (β n) :=
    ⟨fun n => T^[n] ⟨fun _ => v, rfl, fun _ _ => ⟨differentiableAt_const _, mem_closedBall_self w873201.le⟩⟩,
      fun n => Function.iterate_succ_apply' _ _ _⟩
  have w994276 : ∀ x ∈ closedBall v ρ, ∀ y ∈ closedBall v ρ, ∀ c, dist x y ≤ c → dist (F x) (F y) ≤ K * c := fun x hx y hy c e =>
    (hK.dist_le_mul x (hρ hx).1.2 y (hρ hy).1.2).trans (mul_le_mul_of_nonneg_left e K.2)
  have w281695 : ∀ n, ∀ s ∈ ball (0 : ℂ) r, dist ((β n).1 s) ((β (n + 1)).1 s) ≤ 4 * ρ / 2 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have := dist_triangle_right ((β 0).1 s) ((β 1).1 s) v
      have a := mem_closedBall.1 ((β 0).2.2 s hs).2
      have b := mem_closedBall.1 ((β 1).2.2 s hs).2
      rw [pow_zero, div_one]
      linarith
    | succ n ih =>
      intro s hs
      have := mv _ _ _ (fun x hx => ⟨(hT (β n) x hx).fun_sub (hT (β (n + 1)) x hx), (dist_eq_norm _ _).symm.trans_le
        (w994276 _ ((β n).2.2 x hx).2 _ ((β (n + 1)).2.2 x hx).2 _ (ih x hx))⟩) s hs
      rw [(T _).2.1, (T _).2.1, sub_self, sub_zero, ← hβ, ← hβ, mul_right_comm] at this
      rw [dist_eq_norm]
      exact this.trans ((mul_le_mul_of_nonneg_right r2 (by positivity)).trans_eq (by ring))
  have lim := fun s hs => (cauchySeq_of_le_geometric_two fun n => w281695 n s hs).tendsto_limUnder
  refine ⟨fun s => limUnder atTop fun n => (β n).1 s, tendsto_nhds_unique (lim 0 (mem_ball_self w575353)) (by
    simp only [fun n => (β n).2.1]; exact tendsto_const_nhds), ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) w575353] with s hs
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (f := fun n => (β (n + 1)).1) (f' := fun n s => F ((β n).1 s))
    (g' := fun s => F (limUnder atTop fun n => (β n).1 s)) isOpen_ball
    (tendstoUniformlyOn_iff.2 fun ε ε0 => ?_) (.of_forall fun n => by rw [hβ]; exact hT _)
    (fun x hx => (lim x hx).comp (tendsto_add_atTop_nat 1)) hs
  have t0 := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop (4 * ρ)).const_mul (K : ℝ)
  rw [mul_zero] at t0
  filter_upwards [t0.eventually_lt_const ε0] with n hn x hx
  rw [dist_comm]
  exact (w994276 _ ((β n).2.2 x hx).2 _ (isClosed_closedBall.mem_of_tendsto (lim x hx) (.of_forall fun n => ((β n).2.2 x hx).2)) _
    (dist_le_of_le_geometric_two_of_tendsto (fun n => w281695 n x hx) (lim x hx) n)).trans_lt hn

end w581521.G.w235710
