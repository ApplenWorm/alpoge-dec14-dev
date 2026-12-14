import P.M23159
import P.M88500

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.G
open Filter Topology Metric Function

theorem w584159 {B : ℂ → ℂ} {a t s : ℂ} {R : ℝ} (h : AnalyticOnNhd ℂ B (ball a R)) (m : s ∈ ball a R) (n : B s ≠ 0) (k : t ∈ ball a R) :
    ∀ᶠ u in 𝓝[≠] t, B u ≠ 0 := (h t k).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun z =>
  n (h.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a R).isPreconnected k z m)
theorem v122109 {F B : ℂ → ℂ} {R C : ℝ} (f : AnalyticOnNhd ℂ F (ball 0 R)) (b : AnalyticOnNhd ℂ B (ball 0 R)) (w588463 : 1 < R)
    (h : ∀ t ∈ ball (0 : ℂ) R, ‖F t / B t‖ ≤ C) (n0 : B 0 ≠ 0) (n1 : B 1 ≠ 0) : dist (F 1 / B 1) (F 0 / B 0) ≤ (C + C) / R := by
  classical
  have m0 := mem_ball_self (x := (0 : ℂ)) (one_pos.trans w588463)
  let φ := fun t => if B t = 0 then limUnder (𝓝[≠] t) (F / B) else F t / B t
  have d : ∀ t ∈ ball (0 : ℂ) R, DifferentiableAt ℂ φ t := fun t m => by
    by_cases z : B t = 0
    · have e := (eventually_nhdsWithin_iff.1 (w584159 b m0 n0 m)).and (isOpen_ball.eventually_mem m)
      refine ((Complex.differentiableOn_update_limUnder_of_bddAbove (f := F / B) e (fun u k => ((f u k.1.2).div (b u k.1.2)
        (k.1.1 k.2)).differentiableAt.differentiableWithinAt) ⟨C, Set.forall_mem_image.2 fun u k => h u k.1.2⟩).differentiableAt
          e).congr_of_eventuallyEq (e.mono fun u k => ?_)
      rcases eq_or_ne u t with rfl | l
      exacts [(if_pos z).trans (update_self _ _ (F / B)).symm, (if_neg (k.1 l)).trans (update_of_ne l _ (F / B)).symm]
    exact ((f t m).div (b t m) z).differentiableAt.congr_of_eventuallyEq (((b t m).continuousAt.eventually_ne z).mono fun u k => if_neg k)
  have l : ∀ t ∈ ball (0 : ℂ) R, ‖φ t‖ ≤ C := fun t m => le_of_tendsto ((d t m).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (((w584159 b m0 n0 m).and ((isOpen_ball.eventually_mem m).filter_mono nhdsWithin_le_nhds)).mono fun u k =>
      (congrArg norm (if_neg k.1)).trans_le (h u k.2))
  simpa [φ, n0, n1] using Complex.dist_le_div_mul_dist_of_mapsTo_ball (fun t m => (d t m).differentiableWithinAt) (fun t m =>
    mem_closedBall_iff_norm.2 (norm_sub_le_of_le (l t m) (l 0 m0))) (z := 1) (by simpa using w588463)
theorem v807956 {n : ℕ} {f b : (Fin n → ℂ) → ℂ} {v : Fin n → ℂ} {r C : ℝ} (w575353 : 0 < r) (hf : AnalyticOnNhd ℂ f (ball v (4 * r)))
    (hb : AnalyticOnNhd ℂ b (ball v (4 * r))) (h : ∀ u ∈ ball v (4 * r), ‖f u / b u‖ ≤ C) (d : ∀ u ∈ ball v r, ∃ᶠ w in 𝓝 u, b w ≠ 0) :
    ∃ g, AnalyticAt ℂ g v ∧ ∀ u ∈ ball v r, b u ≠ 0 → f u / b u = g u := by
  have s : ball v r ⊆ ball v (4 * r) := ball_subset_ball (by linarith)
  obtain ⟨g, g1, g2⟩ := (LipschitzOnWith.of_dist_le' (f := f / b) (s := {u ∈ ball v r | b u ≠ 0}) (K := (C + C) / (3 * r))
    fun u m w k => by
      rcases eq_or_ne u w with rfl | n
      · simp
      have p := dist_pos.2 n
      have a : ∀ t ∈ ball (0 : ℂ) (3 * r / dist u w), w + t • (u - w) ∈ ball v (4 * r) := fun t l => by
        have := (lt_div_iff₀ p).1 (mem_ball_zero_iff.1 l)
        refine (dist_triangle _ w v).trans_lt ?_
        rw [dist_self_add_left, norm_smul, ← dist_eq_norm]
        linarith [mem_ball.1 k.1]
      have e : ∀ t : ℂ, AnalyticAt ℂ (fun t : ℂ => w + t • (u - w)) t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have := v122109 (fun t l => (hf _ (a t l)).comp_of_eq (e t) rfl) (fun t l =>
        (hb _ (a t l)).comp_of_eq (e t) rfl) ((one_lt_div p).2 (by linarith [dist_triangle_right u w v, mem_ball.1 m.1, mem_ball.1 k.1]))
        (fun t l => h _ (a t l)) (by simpa using k.2) (by simpa using m.2)
      simp only [comp_apply, one_smul, zero_smul, add_zero, add_sub_cancel] at this
      exact this.trans_eq (by rw [div_div_eq_mul_div, mul_div_right_comm])).extend_finite_dimension
  refine ⟨g, w174642.w247140.w124559 w575353 g1.continuous.continuousOn fun x m i => ?_, fun u m n => g2 ⟨m, n⟩⟩
  have := frequently_iff_neBot.1 ((d x m).and_eventually (isOpen_ball.eventually_mem m))
  have e : ∀ (w : Fin n → ℂ) t, AnalyticAt ℂ (update w i) t := fun w => Differentiable.analyticAt fun t => (hasDerivAt_update w i t).differentiableAt
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝 x ⊓ 𝓟 {w | b w ≠ 0 ∧ w ∈ ball v r}) (F := fun w t => g (update w i t))
    (TendstoUniformlyOn.tendstoLocallyUniformlyOn (g1.uniformContinuous.comp_tendstoUniformlyOn (tendstoUniformlyOn_iff.2 fun ε e0 =>
      mem_inf_of_left (mem_of_superset (ball_mem_nhds x e0) fun w k t _ => (dist_pi_lt_iff e0).2 fun j => ?_))))
    (mem_inf_of_right fun w k t l => ?_) isOpen_ball
  · rcases eq_or_ne j i with rfl | n
    · simpa using e0
    simpa [n] using (dist_pi_lt_iff e0).1 (mem_ball'.1 k) j
  have a : ∀ t ∈ ball (v i) r, update w i t ∈ ball v r := fun t l => (dist_pi_lt_iff w575353).2 fun j => by
    rcases eq_or_ne j i with rfl | n
    · simpa using l
    simpa [n] using (dist_pi_lt_iff w575353).1 k.2 j
  have B := fun t l => (hb _ (s (a t l))).comp (e w t)
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (((w584159 B ((dist_pi_lt_iff w575353).1 k.2 i)
    (by simpa using k.1) l).and ((isOpen_ball.eventually_mem l).filter_mono nhdsWithin_le_nhds)).mono fun u q => ?_)
      (g1.continuous.continuousAt.comp (e w t).continuousAt)).differentiableAt.differentiableWithinAt
  exact (((hf _ (s (a u q.2))).comp (e w u)).div (B u q.2) q.1).differentiableAt.congr_of_eventuallyEq
    ((((B u q.2).continuousAt.eventually_ne q.1).and (isOpen_ball.eventually_mem q.2)).mono fun z y => (g2 ⟨a z y.2, y.1⟩).symm)

theorem w404077 : w120082 := fun n Ω f b o c hf hb ⟨v₀, m₀, n₀⟩ w236842 => by
  have d : ∀ u ∈ Ω, ∃ᶠ w in 𝓝 u, b w ≠ 0 := fun u m z => n₀ (hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m
    (z.mono fun _ => not_not.1) m₀)
  have : ∀ v ∈ Ω, ∃ g, AnalyticAt ℂ g v ∧ ∀ᶠ u in 𝓝 v, f u = b u * g u := fun v m => by
    obtain ⟨C, h⟩ := w236842 v m
    obtain ⟨r, w575353, k⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (o.eventually_mem m))
    rw [← mul_div_cancel₀ r four_ne_zero] at k
    have s : ball v (r / 4) ⊆ ball v (4 * (r / 4)) := ball_subset_ball (by linarith)
    obtain ⟨g, g1, g2⟩ := v807956 (C := |C|) (div_pos w575353 four_pos) (fun u l => hf u (k u l).2) (fun u l => hb u (k u l).2) (fun u l =>
      (norm_div _ _).trans_le (div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg C) ((k u l).1.trans (mul_le_mul_of_nonneg_right
        (le_abs_self C) (norm_nonneg _))))) fun u l => d u (k u (s l)).2
    refine ⟨g, g1, mem_of_superset (ball_mem_nhds v (div_pos w575353 four_pos)) fun u l => (em (b u = 0)).elim (fun z => ?_) fun z =>
      ((div_eq_iff z).1 (g2 u l z)).trans (mul_comm _ _)⟩
    simpa [z] using (k u (s l)).1
  choose! g g1 g2 using this
  refine ⟨fun v => g v v, fun v m => (g1 v m).congr ?_, fun v m => (g2 v m).self_of_nhds⟩
  filter_upwards [o.eventually_mem m, (g1 v m).eventually_analyticAt, (g2 v m).eventually_nhds] with u a k e
  exact tendsto_nhds_unique_of_frequently_eq k.continuousAt (g1 u a).continuousAt (((d u a).and_eventually (e.and (g2 u a))).mono
    fun w z => mul_left_cancel₀ z.1 (z.2.1.symm.trans z.2.2))

end w581521.v132643.G
