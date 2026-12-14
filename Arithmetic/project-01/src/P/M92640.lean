import P.M25578

namespace w242173.K

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι κ : Type} [Fintype ι] [Fintype κ]
  {U : Set E} {f : E → ι → ℂ}

def w539138 (U : Set E) (f : E → ι → ℂ) : Set (ι → ℂ) := {z | ∃ u ∈ U, ∃ c : ℂ, z = c • f u}

theorem w566942 (h : Cone U f) : IsClosed (w539138 U f) := by
  obtain ⟨K, hK, KU, hc⟩ := h.w115587
  have w130284 : ContinuousOn f K := h.w464246.continuousOn.mono KU
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' w130284.norm (a := 0) fun k hk =>
    norm_pos_iff.2 (h.ne k (KU hk))
  refine isClosed_of_closure_subset fun v w573381 => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • f w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (w130284.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • f w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, u, hu, c, rfl⟩
      obtain ⟨k, hk, c', e⟩ := hc u hu
      rw [e, smul_smul] at hz ⊢
      refine ⟨(c * c', k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, w573381⟩)
  exact ⟨w.2, KU hw.2, w.1, rfl⟩

theorem w476233 (h : Cone U f) {w : ℂ × E} (hw : w.2 ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × E => w.1 • f w.2) w :=
  analyticAt_fst.smul ((h.w464246 _ hw).comp analyticAt_snd)

theorem w092530 (P : MvPolynomial ι ℂ) (z : ι → ℂ) : AnalyticAt ℂ (fun z => eval z P) z :=
  AnalyticOnNhd.eval_mvPolynomial P z trivial

theorem w379508 (h : Cone U f) {P Q : MvPolynomial ι ℂ} (e : ∀ z ∈ w539138 U f, eval z (P * Q) = 0) :
    (∀ z ∈ w539138 U f, eval z P = 0) ∨ ∀ z ∈ w539138 U f, eval z Q = 0 := by
  refine or_iff_not_imp_left.2 fun hP => ?_
  push Not at hP
  obtain ⟨_, ⟨u, hu, c, rfl⟩, hP⟩ := hP
  have w464246 : ∀ P : MvPolynomial ι ℂ, AnalyticOnNhd ℂ (fun w : ℂ × E => eval (w.1 • f w.2) P)
      (Set.univ ×ˢ U) := fun P w hw => (w092530 P _).comp (w476233 h hw.2)
  have := (w464246 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod h.conn)
    (z₀ := (c, u)) ⟨trivial, hu⟩ (by
      filter_upwards [(w464246 P (c, u) ⟨trivial, hu⟩).continuousAt.eventually_ne hP,
        continuousAt_snd.eventually (h.isOpen.mem_nhds hu)] with w h1 h2
      exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e _ ⟨_, h2, _, rfl⟩))).resolve_left h1)
  rintro _ ⟨u, hu, c, rfl⟩
  exact this (x := (c, u)) ⟨trivial, hu⟩

theorem w058892 (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.eval₂_add]; exact ha.add hb
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial]
    exact ((w092530 a _).comp analyticAt_fst).mul (analyticAt_snd.pow n)

theorem w485174 (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    fderiv ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p (0, 1) =
      (Q.map (eval p.1)).derivative.eval p.2 := by
  have a := (w058892 Q p).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
  exact a.unique (((Q.map (eval p.1)).hasDerivAt p.2).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (Polynomial.eval_map _ _).symm))

theorem w486420 [FiniteDimensional ℂ E] (h : Cone U f)
    (hκ : Fintype.card κ ≤ Module.finrank ℂ E + 1) {u : E} (hu : u ∈ U) {c : ℂ} (hc : c ≠ 0)
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (c • f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (c • f u))) (hq' : fderiv ℂ q (Ψ (c • f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (c • f u)))
    (h₁ : ∀ z ∈ w539138 U f, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (c • f u), z ∈ w539138 U f → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (c • f u)), q p = 0 → ∃ z ∈ w539138 U f, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have w020604 := w476233 h (w := (c, u)) hu
  have w576628 : AnalyticAt ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) := hΨ.comp_of_eq w020604 rfl
  have w614768 := w576628.hasStrictFDerivAt
  generalize fderiv ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) = Γ' at w614768
  have w535036 : ∀ᶠ w : ℂ × E in 𝓝 (c, u), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (c • f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp (c, u) w614768.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) (c, u)).congr_of_eventuallyEq
      (w535036.mono fun w hw => h₁ _ ⟨_, hw, _, rfl⟩))
  have w506766 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, u))).smul
    ((h.w464246 u hu).differentiableAt.hasFDerivAt.comp (c, u) hasFDerivAt_snd)
  have e2 := (hΦ.hasFDerivAt.comp (c, u) w614768.hasFDerivAt).unique (w506766.congr_of_eventuallyEq (by
    filter_upwards [w535036, w020604.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, _, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, t⟩ e
    have k : Γ' (a, t) = (0, (Γ' (a, t)).2) := Prod.ext e rfl
    have w456038 := DFunLike.congr_fun e1 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, lin] at w456038
    rw [(mul_eq_zero.1 w456038).resolve_right hq'] at k
    have w475049 := DFunLike.congr_fun e2 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at w475049
    have w303567 : c • fderiv ℂ f u t + a • f u = 0 := by simpa using w475049.symm
    obtain rfl := h.w729444 u hu t (-(c⁻¹ * a)) (by
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hc]
      exact eq_neg_of_add_eq_zero_left w303567)
    rw [map_zero, smul_zero, zero_add] at w303567
    rw [(smul_eq_zero.1 w303567).resolve_right (h.ne u hu)]
    rfl
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa [add_comm] using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp (c, u) w614768).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w : ℂ × E => (Ψ (w.1 • f w.2)).1)
    (w535036.and (w576628.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨w247127, w187560⟩, e⟩ p0
  refine ⟨_, ⟨_, w247127, w.1, rfl⟩, ?_⟩
  have k := lo p1 w187560
  have z := h₁ _ ⟨_, w247127, w.1, rfl⟩
  generalize Ψ (w.1 • f w.2) = p' at k e z
  have w456038 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, w456038] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem w949322 {Q : Polynomial (MvPolynomial κ ℂ)} (hm : Q.Monic) (w009972 : κ → ℂ) :
    ∃ C : ℝ, ∀ η ∈ Metric.closedBall w009972 1, ∀ t, Q.eval₂ (eval η) t = 0 → ‖t‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall w009972 1).exists_bound_of_continuousOn
    (f := fun η (k : Fin Q.natDegree) => eval η (Q.coeff k))
    (continuous_pi fun k => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨B + 1, fun η hη t ht => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (hm.map (eval η)).ne_zero
    ((Polynomial.eval_map _ _).trans ht)
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map] at this
  have k : (Finset.range Q.natDegree).sup (‖(Q.map (eval η)).coeff ·‖₊) ≤
      ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖₊ := Finset.sup_le fun k hk => by
    rw [Polynomial.coeff_map]
    exact nnnorm_le_pi_nnnorm (fun k : Fin Q.natDegree => eval η (Q.coeff k))
      ⟨k, Finset.mem_range.1 hk⟩
  have k' : ‖t‖ ≤ ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖ + 1 := by
    exact_mod_cast this.le.trans (add_le_add_left k 1)
  linarith [hB η hη]

theorem w581088 {p : Polynomial ℂ} (hm : p.Monic) {t : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖p.eval t‖ < δ ^ p.natDegree) : ∃ r, p.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra c
  push Not at c
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, δ ≤ ‖t - r‖) → δ ^ s.card ≤ ‖(s.map (t - ·)).prod‖ :=
    fun s => Multiset.induction_on s (by simp) fun a s ih hs => by
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm,
    (IsAlgClosed.splits p).natDegree_eq_card_roots] at h
  exact h.not_ge (k _ fun r hr => c r (Polynomial.isRoot_of_mem_roots hr))

theorem w228199 {D : MvPolynomial κ ℂ} (h : D ≠ 0) (w009972 : κ → ℂ) :
    ∃ᶠ η in 𝓝 w009972, eval η D ≠ 0 := fun c => h (MvPolynomial.funext fun _ =>
  (AnalyticOnNhd.eval_mvPolynomial D).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (z₀ := w009972) trivial (c.mono fun _ e => not_not.1 e) trivial)

end w242173.K
