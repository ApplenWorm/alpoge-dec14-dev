import P.M99354
import P.M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w904834
variable {n : ℕ} {Z X : w990568 n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : w289150 n Z.M} {c' d' : w289150 n X.M} {z : Z.M} {f g : E n → ℂ}

theorem w185802 (C : v285448) (hc : w660551 c) (h : z ∈ c.source) : (v511422 (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.w400965 n).1 _ (v972529.w422065 C hc h)).1, e] at p
  simp at p

theorem w648164 (C : v285448) (hψ : v607959 ψ F) (h : Pair ψ c c' z) : (v511422 (v797047 ψ z)).det * (v511422 (toP c (c z))).det =
    (v511422 (toP c' (c' (ψ z)))).det * (v511422 (fderiv ℝ (v807956 ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.w400965 n).1 _ (v972529.w263984 C hψ z)).2.2.1, ← ((C.w400965 n).1 _ (v972529.w422065 C h.2.1 h.2.2.2)).2.2.1,
    v972529.v233583 C hψ h]

def w063846 (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : w289150 n Z.M) (c' : w289150 n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (v511422 (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (v511422 (v797047 ψ x)).det

theorem v584265 (C : v285448) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, w063846 ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, w063846 ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (v511422 (v797047 ψ x)).det = 0) :
    (v511422 (toP c' (c' (ψ z)))).det * (g (d z) / (v511422 (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, w466850, -⟩ := k.self_of_nhds
  have h2 : w608761 (d' ∘ c'.symm) (c' (ψ z)) := v972529.w623332 p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (v972529.w683317 C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (v511422 (v159054 c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (v972529.w088230 C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (w466850.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (v972529.w683317 C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := w185802 C q.2.1 q.2.2.2
  rw [(v972529.w683317 C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem v867707 (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end w675311.w776185.w904834

namespace w675311.w776185
open w904834 Classical in
theorem w028316 : v285448 → v714409 → w370167 := fun C w464246 n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : v607959 ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, w063846 ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [v972529.w264126 hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (w185802 C a.1 a.2.2.1) ?_⟩
    unfold w229792 at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, w648164 C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (v511422 (v797047 ψ x)).det = 0 then 0 else f z (c z z) / (v511422 (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (v511422 (v797047 ψ x)).det = 0
    · refine (v972529.w486100 (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((v972529.w486100 (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (v511422 (v797047 ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (v511422 (fderiv ℝ (v807956 ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((v972529.w264126 hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (w185802 C b.1 b.2.2.1), w648164 C o b, mul_eq_zero_iff_left (w185802 C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (v511422 (fderiv ℝ (v807956 ψ (c z) (c' z)) y)).det) (c z z) :=
        w464246 n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => v972529.w088230 C e)
      filter_upwards [v867707 a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, v972529.w882759 s.2.2.1]
      exact v584265 C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := w185802 C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end w675311.w776185
