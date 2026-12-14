import P.M52665
import P.M20186

set_option autoImplicit false
set_option pp.maxSteps 12
noncomputable section
namespace w581521.Z.w424017
open Matrix Complex MvPolynomial Filter Topology Metric
open w810138 (w890648 w536605)
open w810138.F (w340002 w071643 v343061)
open w581521.v783488 (w122178)
open w581521.w964983.P (v879687 w942315 w195088 w917342 w171605 E)

theorem w254582 {m : ℕ} (f : ℂ → Fin m → ℂ) {R : MvPolynomial (Fin m) ℂ} (w669257 : R ≠ 0)
    (h : ∀ t ∈ ball (0 : ℂ) 1, eval (f t) R = 0) : ∃ a < m, w890648 a f := by
  cases m with
  | zero => exact (w669257 (MvPolynomial.funext fun x => (congrArg (eval · R) (Subsingleton.elim _ _)).trans
      ((h 0 (mem_ball_self one_pos)).trans (map_zero _).symm))).elim
  | succ m =>
    refine ⟨m, m.lt_succ_self, fun j => ?_⟩
    by_cases c : Function.Injective j
    · let e := Equiv.ofBijective j (Finite.injective_iff_bijective.1 c)
      refine ⟨rename e.symm R, (map_ne_zero_iff _ (rename_injective _ e.symm.injective)).2 w669257, fun t ht => ?_⟩
      rw [eval_rename]
      exact (congrArg (eval · R) (_root_.funext fun i => congrArg (f t) (e.apply_symm_apply i))).trans (h t ht)
    · obtain ⟨a, a', v, u⟩ := Function.not_injective_iff.1 c
      exact ⟨X a - X a', sub_ne_zero.2 (X_injective.ne u), fun t _ => by simp [v]⟩
theorem v729306 {n m : ℕ} (q : Option (Fin m) × Option (Fin m) → w427199 n ℂ) : ∃ Q : w427199 n (MvPolynomial (Fin m) ℂ),
    ∀ η i j, eval η (Q i j) = G.w914363 q η i j := by
  refine ⟨of fun i j => ∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (q a i j), fun η i j => ?_⟩
  have : ∀ o : Option (Fin m), eval η (o.elim 1 X) = o.elim 1 η := by rintro (_ | _) <;> simp
  simp only [of_apply, map_sum, map_mul, eval_C, G.w914363, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, this]
theorem v078156 {n m ρ : ℕ} (Q : w427199 n (MvPolynomial (Fin m) ℂ)) (P T : w427199 n ℂ) (g : Fin ρ → w427199 n ℂ) (b : Fin ρ → ℂ) :
    ∃ R : MvPolynomial (Fin m) ℂ, ∀ η, eval η R = ∑ a, b a * (v879687 P (g a * Q.map (eval η) * T)).det := by
  refine ⟨∑ a, C (b a) * (P.map C * ((g a).map C * Q * T.map C) * P.map C + (1 - P.map C)).det, fun η => ?_⟩
  have : ∀ A : w427199 n ℂ, (eval η).mapMatrix (A.map C) = A := fun A => Matrix.ext fun i j => eval_C _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_C, RingHom.map_det, map_add, map_sub, map_one, map_mul, map_mul, map_mul, map_mul, this, this, this]
  rfl
theorem rel {s : ℕ} {κ : Type} {η : κ → ℂ} {I : Fin s → κ} (h : w328365 η I) (j : κ) :
    ∃ P : Polynomial (MvPolynomial (Fin s) ℚ), P ≠ 0 ∧ ∀ y ∈ w249891 η,
      (P.map (aeval (y ∘ I) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom).eval (y j) = 0 := by
  obtain ⟨p, p0, hp⟩ := h.2 j
  have key : ∀ (P : Polynomial (MvPolynomial (Fin s) ℚ)) (y : κ → ℂ), aeval y (MvPolynomial.map (algebraMap ℚ ℂ)
      (P.eval₂ (rename I : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom (X j))) =
        (P.map (aeval (y ∘ I) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom).eval (y j) := fun P y => by
    rw [aeval_map_algebraMap, Polynomial.eval_map]
    refine (Polynomial.hom_eval₂ P _ (aeval y : MvPolynomial κ ℚ →ₐ[ℚ] ℂ).toRingHom (X j)).trans ?_
    exact congrArg₂ (fun f a => P.eval₂ f a) (RingHom.ext fun a => aeval_rename _ _ _) (aeval_X _ _)
  refine ⟨p.map h.1.aevalEquiv.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff h.1.aevalEquiv.symm.injective).2 p0,
    fun y hy => (key _ y).symm.trans (hy _ (Ideal.subset_span ⟨fun m => ?_, (key _ η).trans ?_⟩))⟩
  · rw [coeff_map]
    exact SubfieldClass.ratCast_mem w340002 _
  · rw [Polynomial.map_map, Polynomial.eval_map]
    exact (congrArg (fun f => p.eval₂ f (η j)) (RingHom.ext fun a => (h.1.algebraMap_aevalEquiv _).symm.trans
      (congrArg _ (h.1.aevalEquiv.apply_symm_apply a)))).trans hp
theorem w928543 (tb : w810138.w240694) {s : ℕ} {κ : Type} {η : κ → ℂ} {I : Fin s → κ} (h : w328365 η I) (u : w779472 s) {β : ℂ → κ → ℂ}
    (w464246 : w810138.w750543 β) (hβ : ∀ t ∈ ball (0 : ℂ) 1, β t ∈ w249891 η ∧ β t ∘ I = η ∘ I + t • u) : w890648 1 β := by
  refine (tb Unit κ 1 (fun t _ => t) β (fun _ => differentiableOn_id) w464246 fun j =>
    ⟨X 0 - X 1, sub_ne_zero.2 (X_injective.ne zero_ne_one), fun t _ => by simp⟩).2 fun j => ?_
  obtain ⟨P, P0, hP⟩ := rel h j
  let φ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial Unit ℂ := aeval fun i => C (η (I i)) + X () * C (u i)
  have e : ∀ t : ℂ, (P.map φ.toRingHom).map (eval fun _ => t) =
      P.map (aeval (η ∘ I + t • u) : MvPolynomial (Fin s) ℚ →ₐ[ℚ] ℂ).toRingHom := fun t => by
    rw [Polynomial.map_map]
    exact congrArg P.map (ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [φ])
  refine ⟨P.map φ.toRingHom, ⟨0, mem_ball_self one_pos, ?_⟩, fun t ht => ?_⟩
  · rw [e, zero_smul, add_zero]
    exact (Polynomial.map_ne_zero_iff h.1).2 P0
  · rw [e, ← (hβ t ht).2]
    exact hP _ (hβ t ht).1
theorem v537254 (tb : w810138.w240694) (ch : N.w722121) (w109143 : N.w781405) (w333150 : G.w939118) (w043879 : G.w016293) {D : w063846} (c : w122178 D) {U : w508236 D.n} {p : w295602 D.n ℝ}
    (hU : D.w496948 U p) {v : ℂ → w779472 c.N} (w464246 : AnalyticOnNhd ℂ v (ball 0 1))
    (w573381 : ∀ t ∈ ball (0 : ℂ) 1, v t ∈ c.Ω ∧ c.pt (v t) ∈ D.v460018 U p) (w754461 : D.w676963 fun t => c.pt (v t))
    (rk : ∀ a, w890648 a (fun t => D.co D.y₀ (c.pt (v t))) → D.w457948 U p ≤ a) {ρ : ℕ} (g : Fin ρ → w427199 D.n ℂ) (b : Fin ρ → ℂ)
    (h0 : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ a, b a * D.w825404 (g a) (c.pt (v t)) = 0) :
    ∀ x ∈ D.v460018 U p, ∑ a, b a * D.w825404 (g a) x = 0 := fun x hx => by_contra fun n => by
  obtain ⟨q, η, S, -, h⟩ := w333150 D c U p hU
  obtain ⟨Q, hQ⟩ := v729306 q
  have hQ' : ∀ ξ, Q.map (eval ξ) = G.w914363 q ξ := fun ξ => Matrix.ext (hQ ξ)
  obtain ⟨x1, w838305, -⟩ := c.bij.2 x hx.1
  obtain ⟨R, hR⟩ := v078156 Q (D.v132842 D.y₀) (S (c.cd x) * D.v132842 x * E D x) g b
  have hx2 := (h _ x1).2.2
  rw [w838305] at hx2
  have w669257 : R ≠ 0 := fun z => n (by
    have := hR (η (c.cd x))
    rw [z, map_zero, hQ'] at this
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) this.symm
    have e : G.w914363 q (η (c.cd x)) * (S (c.cd x) * (D.v132842 x * (E D x * D.v132842 D.y₀))) = E D x * D.v132842 D.y₀ := by
      rw [← mul_assoc, ← mul_assoc, (hx2 hx).2, (w171605 ch w109143 hx.1).a]
    rw [w917342]
    exact congrArg (fun A : w427199 D.n ℂ => b a * A.det) (w195088 (by simp only [mul_assoc, e])))
  have ae : ∀ i, AnalyticOnNhd ℂ (fun t => η (v t) i) (ball 0 1) := fun i t ht =>
    analyticAt_pi_iff.1 ((h _ (w573381 t ht).1).1.comp (w464246 t ht)) i
  have z : ∀ t ∈ ball (0 : ℂ) 1, eval (η (v t)) R = 0 :=
    (AnalyticOnNhd.aeval_mvPolynomial (f := fun t => η (v t)) ae R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (by
      filter_upwards [h0, ball_mem_nhds (0 : ℂ) one_pos] with t a ht
      have m := w171605 ch w109143 (w573381 t ht).2.1
      have e1 := ((h _ (w573381 t ht).1).2.2 (w573381 t ht).2).1
      rw [sub_mul, one_mul, sub_eq_zero] at e1
      generalize c.pt (v t) = y at a m e1
      have e2 : G.w914363 q (η (v t)) = E D y * (D.v132842 D.y₀ * ((E D y)⁻¹ * D.v132842 y * G.w914363 q (η (v t)))) := by
        rw [← mul_assoc (D.v132842 D.y₀), m.b, mul_assoc, mul_nonsing_inv_cancel_left _ _ m.u, ← e1]
      refine (hR _).trans ?_
      rw [hQ', e2]
      generalize (E D y)⁻¹ * D.v132842 y * G.w914363 q (η (v t)) = W
      generalize S (c.cd x) * D.v132842 x * E D x = T
      have w694113 : ∀ i, b i * (v879687 (D.v132842 D.y₀) (g i * (E D y * (D.v132842 D.y₀ * W)) * T)).det =
          b i * D.w825404 (g i) y * (v879687 (D.v132842 D.y₀) (W * T)).det := fun i => by
        rw [w917342, mul_assoc (b i), ← det_mul, ← w942315 m.p]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => w694113 i, ← Finset.sum_mul, a, zero_mul]
      rfl)
  obtain ⟨a, lt, ha⟩ := w254582 (fun t => η (v t)) w669257 z
  have w499379 : w810138.w750543 (w536605 fun t => G.w914363 q (η (v t))) := fun i =>
    (AnalyticOnNhd.aeval_mvPolynomial (f := fun t => η (v t)) ae (Q i.1 i.2)).differentiableOn.congr fun t _ => (hQ _ _ _).symm
  refine lt.not_ge (rk a (w043879 D _ _ a w754461 w499379 (fun t ht => ?_) ((tb _ _ a _ _ (fun i => (ae i).differentiableOn) w499379 ha).2
    fun j => ⟨Polynomial.X - Polynomial.C (Q j.1 j.2), ⟨0, mem_ball_self one_pos,
      ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t _ => by simp [w536605, hQ]⟩)))
  have := (h _ (w573381 t ht).1).2.2 (w573381 t ht).2
  exact ⟨this.1, _, (mul_assoc _ _ _).symm.trans this.2⟩

theorem w511271 (tb : w810138.w240694) (ch : N.w722121) (w109143 : N.w781405) (w333150 : G.w939118) (w043879 : G.w016293) (w273546 : w468798) : w186690 := by
  intro D M κ _ θ 𝒯 M0 w654583 bs c s η I z c₁ p hp hB hz z0 t0 hS
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  rw [← z0] at p1 p2
  generalize hw : η ∘ I = w₀ at hz p1 p2 hS ⊢
  have w747348 : ∀ᶠ w in 𝓝 w₀, v343061 θ c₁ (c.pt (z w)) c₁ ≠ 0 := (analyticAt_pi_iff.1 hS.1 c₁).continuousAt.eventually_ne (by
    show θ (c.pt (z w₀)) c₁ / θ (c.pt (z w₀)) c₁ ≠ 0
    rw [p2]
    exact div_ne_zero t0 t0)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (hz.eventually_analyticAt.and
    ((hz.continuousAt.eventually_mem (c.op.1.mem_nhds p1)).and (hS.1.eventually_analyticAt.and (hS.2.and w747348))))
  have e2 := half_pos ε0
  have sub : ball w₀ (ε / 2) ⊆ ball w₀ ε := ball_subset_ball (half_le_self ε0.le)
  have q0 : w729349 (0 : w295602 D.n ℚ) = 0 := _root_.funext fun _ => Rat.cast_zero
  obtain w835098 | w835098 := (ball w₀ (ε / 2) \ {w₀}).eq_empty_or_nonempty
  · refine ⟨⊥, ⟨hp, fun x _ x' h => ?_, fun x h => ?_⟩, ?_, fun ρ g b h x hx => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 h, mulVec_zero]; exact zero_mem _
    · rw [(Submodule.mem_bot ℚ).1 h, q0, mulVec_zero]; exact zero_mem _
    · filter_upwards [ball_mem_nhds w₀ e2] with w h
      rw [show w = w₀ from Set.diff_eq_empty.1 w835098 h, p2]
      exact ⟨hp, by rw [sub_self]; exact zero_mem _⟩
    · have le : w398963 (⊥ : w508236 D.n) ≤ ⊥ := Submodule.span_le.2 (by
        rintro _ ⟨y, hy, rfl⟩
        rw [(Submodule.mem_bot ℚ).1 hy, q0]
        exact zero_mem _)
      rw [sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (le hx.2)), ← p2]
      exact h.self_of_nhds
  let A : w508236 D.n → Set (w779472 s) := fun U => {w | c.pt (z w) - p ∈ w398963 U ∧ D.w496948 U p ∧ ∀ (ρ : ℕ) (g : Fin ρ → w427199 D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 w₀, ∑ a, b a * D.w825404 (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.v460018 U p, ∑ a, b a * D.w825404 (g a) x = 0}
  have w511153 : ∀ w ∈ ball w₀ (ε / 2) \ {w₀}, ∃ U, w ∈ A U := fun w ⟨w247127, w187560⟩ => by
    obtain ⟨l, hl⟩ : ∃ l : ℂ → w779472 s, l = fun t => w₀ + t • ((2 : ℂ) • (w - w₀)) := ⟨_, rfl⟩
    have w702372 : l 0 = w₀ := by simp [hl]
    have l1 : l 2⁻¹ = w := by simp [hl]
    have h2 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_two]; norm_num
    have la : ∀ t, AnalyticAt ℂ l t := fun t => by rw [hl]; exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have lb : ∀ t ∈ ball (0 : ℂ) 1, l t ∈ ball w₀ ε := fun t ht => by
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball_iff_norm] at w247127 ⊢
      simp only [hl, add_sub_cancel_left, norm_smul, Complex.norm_two]
      nlinarith [norm_nonneg t, norm_nonneg (w - w₀)]
    have w464246 : AnalyticOnNhd ℂ (fun t => z (l t)) (ball 0 1) := fun t ht => (hε _ (lb t ht)).1.comp (la t)
    have w754461 : D.w676963 fun t => c.pt (z (l t)) := ⟨fun i => ((LinearMap.toContinuousLinearMap
        (LinearMap.proj i ∘ₗ c.B.mulVecLin)).differentiable.comp_differentiableOn w464246.differentiableOn).congr fun t ht => by
        obtain ⟨a, b⟩ := c.bij.1 _ (hε _ (lb t ht)).2.1
        have := (c.bij.2 _ a).2.2
        rw [b] at this
        exact (congrFun this i).symm,
      fun t ht => (c.bij.1 _ (hε _ (lb t ht)).2.1).1, _, h2, fun e => w187560 (by
        simp only [w702372, l1] at e
        exact (hε _ (sub w247127)).2.2.2.1.2.symm.trans ((congrArg (fun y => v343061 θ c₁ y ∘ I) e).trans
          (hε _ (mem_ball_self ε0)).2.2.2.1.2))⟩
    obtain ⟨U, u1, w780697, w991243⟩ := w273546 D M κ θ 𝒯 M0 w654583 bs _ c₁ w754461 fun t ht e => (hε _ (lb t ht)).2.2.2.2 (by rw [v343061, e, div_zero])
    simp only [w702372, p2] at u1 w780697 w991243
    have r1 : w890648 1 fun t => v343061 θ c₁ (c.pt (z (l t))) := w928543 tb hB ((2 : ℂ) • (w - w₀)) (fun i t ht =>
      (analyticAt_pi_iff.1 ((hε _ (lb t ht)).2.2.1.comp (la t)) i).differentiableAt.differentiableWithinAt) fun t ht =>
        ⟨(hε _ (lb t ht)).2.2.2.1.1, (hε _ (lb t ht)).2.2.2.1.2.trans (by rw [hl, hw])⟩
    refine ⟨U, l1 ▸ (w780697 _ h2).2, u1, fun ρ g b h => v537254 tb ch w109143 w333150 w043879 c u1 w464246
      (fun t ht => ⟨(hε _ (lb t ht)).2.1, w780697 t ht⟩) w754461 (fun a ha => Nat.le_of_succ_le_succ (w991243 a 1 ha r1)) g b ?_⟩
    rw [← w702372] at h
    exact (la 0).continuousAt.eventually h
  haveI : Countable (w508236 D.n) := Function.Surjective.countable
    (f := fun s : Finset (w295602 D.n ℚ) => Submodule.span ℚ (s : Set (w295602 D.n ℚ))) fun U => IsNoetherian.noetherian U
  have op : IsOpen (ball w₀ (ε / 2) \ {w₀}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨w₁, m1, w066881⟩ := (dense_iUnion_interior_of_closed (f := fun o : Option (w508236 D.n) =>
    o.elim (ball w₀ (ε / 2) \ {w₀})ᶜ fun U => closure (A U)) (by
      rintro (_ | U)
      exacts [op.isClosed_compl, isClosed_closure]) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases h : w ∈ ball w₀ (ε / 2) \ {w₀}
      · obtain ⟨U, hU⟩ := w511153 w h
        exact ⟨some U, subset_closure hU⟩
      · exact ⟨none, h⟩))).inter_open_nonempty _ op w835098
  obtain ⟨_ | U, w894543⟩ := Set.mem_iUnion.1 w066881
  · exact (interior_subset w894543 m1).elim
  replace w894543 : closure (A U) ∈ 𝓝 w₁ := mem_interior_iff_mem_nhds.1 w894543
  obtain ⟨w₂, -, n1, w570428⟩ := closure_nonempty_iff.1 ⟨_, mem_of_mem_nhds w894543⟩
  refine ⟨U, n1, ?_, w570428⟩
  filter_upwards [ball_mem_nhds w₀ ε0] with w hw'
  refine ⟨(c.bij.1 _ (hε _ hw').2.1).1, by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have fa : AnalyticOnNhd ℝ (fun w => f (c.pt (z w) - p)) (ball w₀ ε) := fun w h =>
    ((LinearMap.toContinuousLinearMap f).analyticAt _).comp (f := fun w => c.pt (z w) - p)
      (((c.w464246.1 _ (hε _ h).2.1).comp (hε _ h).1.restrictScalars).sub analyticAt_const)
  refine f1 (fa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected (sub m1.1) ?_ hw')
  filter_upwards [w894543, isOpen_ball.mem_nhds (sub m1.1)] with u a b
  exact isClosed_singleton.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.1 a).mono fun y hy =>
    (Submodule.eq_bot_iff _).1 f2 _ ⟨_, hy.1, rfl⟩) (fa u b).continuousAt

end w581521.Z.w424017
