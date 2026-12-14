import Mathlib

namespace w277889

open MvPolynomial Filter Topology

private theorem w879835 {h : ℂ → ℂ} {K : ℝ} {e : ℕ} (hK : 0 ≤ K) (hd : Differentiable ℂ h)
    (hb : ∀ s, ‖h s‖ ≤ K * (1 + ‖s‖) ^ e) : ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧ ∀ s, h s = p.eval s := by
  have zero (n : ℕ) (hn : e < n) : iteratedDeriv n h 0 = 0 := by
    have lim : Tendsto (fun R : ℝ => n.factorial * (K * 2 ^ e) / R) atTop (𝓝 0) := tendsto_id.const_div_atTop _
    refine norm_le_zero_iff.1 (ge_of_tendsto lim ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    have w669257 : 0 < R := zero_lt_one.trans_le hR
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := K * 2 ^ e * R ^ e) n w669257 hd.diffContOnCl
      fun z hz => (hb z).trans ?_).trans ?_
    · rw [mem_sphere_zero_iff_norm.1 hz, mul_assoc, ← mul_pow]
      gcongr
      linarith
    · rw [div_le_div_iff₀ (pow_pos w669257 n) w669257, ← mul_assoc, mul_assoc, ← pow_succ]
      gcongr
      exact hn
  refine ⟨∑ i : Fin (e + 1), Polynomial.C ((i.1.factorial : ℂ)⁻¹ * iteratedDeriv i h 0) * Polynomial.X ^ i.1,
    Polynomial.degree_sum_fin_lt _, fun s => ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire' 0 s hd, tsum_eq_sum (s := Finset.range (e + 1)) fun n hn => by
    rw [zero n (by simpa using hn), mul_zero, zero_mul], Finset.sum_range]
  simp [Polynomial.eval_finsetSum]

private theorem w196675 {K : ℝ} {e : ℕ} (hK : 0 ≤ K) {S : Set ℂ} (hS : S.Finite) {h : ℂ → ℂ}
    (hd : ∀ s ∉ S, DifferentiableAt ℂ h s) (hb : ∀ s ∉ S, ‖h s‖ ≤ K * (1 + ‖s‖) ^ e) :
    ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧ ∀ s ∉ S, h s = p.eval s := by
  induction S, hS using Set.Finite.induction_on generalizing h with
  | empty =>
    obtain ⟨p, hp, eq⟩ := w879835 hK (fun s => hd s id) fun s => hb s id
    exact ⟨p, hp, fun s _ => eq s⟩
  | @insert c S hc hS ih =>
    have w305471 : Sᶜ ∈ 𝓝 c := hS.isClosed.isOpen_compl.mem_nhds hc
    have ball : Sᶜ ∩ Metric.ball c 1 ∈ 𝓝 c := inter_mem w305471 (Metric.ball_mem_nhds c one_pos)
    have off {s : ℂ} (h₁ : s ∉ S) (h₂ : s ≠ c) : s ∉ insert c S := fun q => q.elim h₂ h₁
    have w638289 := (Complex.differentiableOn_update_limUnder_of_bddAbove ball
      (fun s hs => (hd s (off hs.1.1 hs.2)).differentiableWithinAt) ⟨K * (1 + (‖c‖ + 1)) ^ e, by
        rintro - ⟨s, hs, rfl⟩
        refine (hb s (off hs.1.1 hs.2)).trans ?_
        have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hs.1.2)
        gcongr⟩).differentiableAt ball
    refine (ih (h := Function.update h c (limUnder (𝓝[≠] c) h)) (fun s hs => ?_) fun s hs => ?_).imp
      fun p hp => ⟨hp.1, fun s hs => by
        rw [← hp.2 s fun q => hs (Or.inr q), Function.update_of_ne fun q => hs (Or.inl q)]⟩
    · obtain rfl | ne := eq_or_ne s c
      · exact w638289
      · refine (hd s (off hs ne)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds ne] with t ht using Function.update_of_ne ht ..
    · obtain rfl | ne := eq_or_ne s c
      · have cont : Continuous fun t : ℂ => K * (1 + ‖t‖) ^ e := by fun_prop
        refine le_of_tendsto_of_tendsto (b := 𝓝[≠] s) (w638289.continuousAt.norm.mono_left nhdsWithin_le_nhds)
          (cont.continuousAt.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds w305471] with t h₁ h₂
        rw [Function.update_of_ne h₁]
        exact hb t (off h₂ h₁)
      · rw [Function.update_of_ne ne]
        exact hb s (off hs ne)

private theorem w293007 {τ : Type} [Fintype τ] [DecidableEq τ] {D : MvPolynomial τ ℂ}
    {a : (τ → ℂ) → ℂ} {K : ℝ} {e : ℕ} (hd : ∀ u, eval u D ≠ 0 → DifferentiableAt ℂ a u)
    (hb : ∀ u, eval u D ≠ 0 → ‖a u‖ ≤ K * (1 + ‖u‖) ^ e) {v : τ → ℂ} (w573381 : eval v D ≠ 0) (i : τ) :
    ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧
      ∀ s, eval (Function.update v i s) D ≠ 0 → a (Function.update v i s) = p.eval s := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb v w573381)) (by positivity)
  let d : Polynomial ℂ := aeval (Function.update (fun k => Polynomial.C (v k)) i Polynomial.X) D
  have value (s : ℂ) : d.eval s = eval (Function.update v i s) D := by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (eval · D) (funext fun k => ?_)
    obtain rfl | ne := eq_or_ne k i
    · simp
    · simp [ne]
  have d0 : d ≠ 0 := fun q => w573381 (by simpa [q] using (value (v i)).symm)
  have fin : {s | eval (Function.update v i s) D = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot d0).subset fun s hs => (value s).trans hs
  refine w196675 (K := K * (1 + ‖v‖) ^ e) (h := fun s => a (Function.update v i s))
    (by positivity) fin (fun s hs => (hd _ hs).comp s (hasDerivAt_update v i s).differentiableAt) fun s hs => ?_
  have size : ‖Function.update v i s‖ ≤ ‖v‖ + ‖s‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    obtain rfl | ne := eq_or_ne k i
    · simp
    · rw [Function.update_of_ne ne]
      exact (norm_le_pi_norm v k).trans (le_add_of_nonneg_right (norm_nonneg s))
  refine (hb _ hs).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg s)]

private theorem w652449 {τ : Type} [Fintype τ] [DecidableEq τ] {T : τ → Set ℂ}
    (hT : ∀ i, (T i).Infinite) {a : (τ → ℂ) → ℂ} {n : ℕ} (h : ∀ v, (∀ k, v k ∈ T k) → ∀ i, ∃ p : Polynomial ℂ,
      p.degree < n ∧ ∀ s ∈ T i, a (Function.update v i s) = p.eval s) (J : Finset τ) {b : τ → ℂ}
    (hb : ∀ k, b k ∈ T k) : ∃ q : MvPolynomial τ ℂ, ∀ u, (∀ k, u k ∈ T k) → a (J.piecewise u b) = eval u q := by
  induction J using Finset.induction_on generalizing b with
  | empty => exact ⟨C (a b), fun u _ => by simp⟩
  | insert i J hi ih =>
    obtain ⟨N, hN, card⟩ := (hT i).exists_subset_card_eq n
    have mem (s : N) (k : τ) : Function.update b i s k ∈ T k := by
      obtain rfl | ne := eq_or_ne k i
      · simpa using hN s.2
      · simpa [ne] using hb k
    choose q hq using fun s : N => ih (mem s)
    refine ⟨∑ s : N, q s * (Lagrange.basis N id s).toMvPolynomial i, fun u hu => ?_⟩
    obtain ⟨p, hp, eq⟩ := h (J.piecewise u b) (fun k => by by_cases c : k ∈ J <;> simp [c, hu k, hb k]) i
    have w148432 := congrArg (Polynomial.eval (u i))
      (Lagrange.eq_interpolate (f := p) (s := N) (v := id) (Set.injOn_id _) (card ▸ hp))
    rw [Finset.piecewise_insert, eq _ (hu i), w148432, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      ← Finset.sum_coe_sort, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← hq s u hu, ← Finset.update_piecewise_of_notMem _ _ _ hi, eq _ (hN s.2)]
    simp

theorem w338453 {τ : Type} [Fintype τ] {D : MvPolynomial τ ℂ} {a : (τ → ℂ) → ℂ} {C : ℝ} {e : ℕ}
    (hd : ∀ u, eval u D ≠ 0 → DifferentiableAt ℂ a u) (hb : ∀ u, eval u D ≠ 0 → ‖a u‖ ≤ C * (1 + ‖u‖) ^ e)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, a u = eval u q := by
  classical
  obtain ⟨ρ, w873201, sub⟩ := Metric.mem_nhds_iff.1 ((MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀)
  have good {u : τ → ℂ} (hu : ∀ k, u k ∈ Metric.ball (u₀ k) ρ) : eval u D ≠ 0 := sub ((dist_pi_lt_iff w873201).2 hu)
  obtain ⟨q, hq⟩ := w652449 (T := fun k => Metric.ball (u₀ k) ρ) (a := a) (n := e + 1)
    (fun k => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ w873201)) (fun v w573381 i => by
      obtain ⟨p, hp, eq⟩ := w293007 hd hb (good w573381) i
      refine ⟨p, hp, fun s hs => eq s (good fun k => ?_)⟩
      obtain rfl | ne := eq_or_ne k i
      · simpa using hs
      · simpa [ne] using w573381 k) Finset.univ fun k => Metric.mem_ball_self w873201
  refine ⟨q, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ w873201] with u hu
  simpa using hq u ((dist_pi_lt_iff w873201).1 hu)

end w277889
