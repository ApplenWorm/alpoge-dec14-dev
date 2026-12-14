import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M98631
import P.M60988
import P.M92640
import P.M52646

open MvPolynomial w242173.K Filter Topology
namespace w357067.K.w196953

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι κ : Type}
  [Fintype ι] [Fintype κ] {U : Set E} {f : E → ι → ℂ}

theorem w090024 (hκ : Fintype.card κ ≤ Module.finrank ℂ E) {u : E} (w535036 : ∀ᶠ w in 𝓝 u, w ∈ U) (w020604 : AnalyticAt ℂ f u)
    (w729444 : Function.Injective (fderiv ℂ f u))
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (f u))) (hq' : fderiv ℂ q (Ψ (f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (f u)))
    (h₁ : ∀ z ∈ f '' U, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (f u), z ∈ f '' U → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (f u)), q p = 0 → ∃ z ∈ f '' U, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have w576628 : AnalyticAt ℂ (fun w => Ψ (f w)) u := hΨ.comp w020604
  have w614768 := w576628.hasStrictFDerivAt
  generalize fderiv ℂ (fun w => Ψ (f w)) u = Γ' at w614768
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp u w614768.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq (w535036.mono fun w hw => h₁ _ ⟨_, hw, rfl⟩))
  have e2 := (hΦ.hasFDerivAt.comp u w614768.hasFDerivAt).unique (w020604.differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [w535036, w020604.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have k : Γ' t = (0, (Γ' t).2) := Prod.ext e rfl
    have w456038 := DFunLike.congr_fun e1 t
    rw [ContinuousLinearMap.comp_apply, k, lin] at w456038
    rw [(mul_eq_zero.1 w456038).resolve_right hq'] at k
    have w475049 := DFunLike.congr_fun e2 t
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at w475049
    exact w729444 (w475049.symm.trans (map_zero _).symm)
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp u w614768).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w => (Ψ (f w)).1) (w535036.and (w576628.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨w247127, w187560⟩, e⟩ p0
  refine ⟨_, ⟨_, w247127, rfl⟩, ?_⟩
  have k := lo p1 w187560
  have z := h₁ _ ⟨_, w247127, rfl⟩
  generalize Ψ (f w) = p' at k e z
  have w456038 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, w456038] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem w763687 (o : IsOpen U) (w464246 : AnalyticOnNhd ℂ f U)
    (w729444 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u)) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ f '' U, eval z P = 0) {x : MvPolynomial ι ℂ} (x₀ : x ∉ I)
    (hc : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {s : ℕ}
    (hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E)
    {y : Fin s → MvPolynomial ι ℂ} (hy : w592318 I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ f '' U := by
  obtain ⟨d1, d2, ⟨g, d3⟩, w485701⟩ := hy
  have w098575 : ∀ z ∈ f '' U, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, w413276, w565278, w904834, w261417⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := w561499 w413276 w565278
  obtain ⟨D₂, D2, w283547⟩ := w485701 x x₀
  choose D₃ G w033410 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have w109557 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => w033410 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have w657949 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => w092530 (y j) z).prod (w092530 g z)
  have w338194 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (w092530 D _).comp analyticAt_fst
  have w079063 : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (w058892 (G i) p).div (w338194 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (w183541 w413276 w565278 (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ f '' U} := by
    have w130284 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (w079063 p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨isClosed_of_closure_subset ?_, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro ⟨p, p1, p2⟩ hp
      refine hc _ (w130284.closure_preimage_subset (f '' U) hp) fun e => ?_
      obtain ⟨z, w617143, w020316, w209388⟩ := w261417 _ _ p2
      obtain rfl : Ψ z = p := Prod.ext w020316 w209388
      exact (fac _ p1).2.1 (w283547 z w617143 (inv z w617143 p1 ▸ e))
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, w617143, w020316, w209388⟩ := w261417 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext w020316 w209388
    obtain ⟨u, hu, rfl⟩ : z ∈ f '' U := inv z w617143 p1 ▸ hp
    have := w090024 hs (o.mem_nhds hu) (w464246 u hu) (w729444 u hu) (w657949 _) (w058892 Q _) (by
      rw [w485174]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (w079063 _ p1).differentiableAt
      (fun z hz => w904834 z (w098575 z hz)) (by
        filter_upwards [((w338194 D _).comp (w657949 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (w098575 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, w617143, w020316⟩ := hp p.2.2
    show Φ p.1 ∈ f '' U
    rwa [← w020316, inv z (w098575 z w617143) (w020316 ▸ p.2.1)]
  refine ⟨D, w109557, fun z hz e => ?_⟩
  have ne : ∃ z ∈ f '' U, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact w109557 (d1 D ((hI _).2 fun z hz => (w048603 y z D).trans (c z hz)))
  obtain ⟨z₀, w617143, w020316⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, w020316, w904834 z₀ (w098575 z₀ w617143)⟩, by
    show Φ (Ψ z₀) ∈ f '' U
    rwa [inv z₀ (w098575 z₀ w617143) w020316]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, w904834 z hz⟩

theorem w407061 (o : IsOpen U) (c : IsPreconnected U) (w464246 : AnalyticOnNhd ℂ f U)
    (w729444 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u))
    (dim : ∀ y : Fin (Module.finrank ℂ E + 1) → ι, ∃ P, P ≠ 0 ∧ ∀ u ∈ U, eval (f u) (rename y P) = 0)
    {x : MvPolynomial ι ℂ} (x₀ : ∃ u ∈ U, eval (f u) x ≠ 0)
    (cl : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {v : ι → ℂ}
    (h : ∀ P, (∀ u ∈ U, eval (f u) P = 0) → eval v P = 0) : v ∈ closure (f '' U) := by
  classical
  obtain ⟨u₀, w407711, x₁⟩ := x₀
  obtain ⟨I, w584435, hI⟩ := w309431.w496364.w340623 o c ⟨u₀, w407711⟩ w464246
  have w255094 : ∀ P ∈ I, eval v P = 0 := fun P hP => h P ((hI P).1 hP)
  have w098575 : ∀ z ∈ closure (f '' U), ∀ P ∈ I, eval z P = 0 := fun z hz P hP =>
    closure_minimal (t := {z | eval z P = 0}) (Set.forall_mem_image.2 ((hI P).1 hP))
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hz
  obtain ⟨s, y, hy⟩ := w137904 I
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E := by
    obtain ⟨s', y', -, a, b⟩ := w309431.w496364.w658002 w584435
    rw [Fintype.card_fin]
    refine le_trans (b := s') (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨Q, q₀, q⟩ := b fun j => y (Fin.castLE l j)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((hy.1 _ ?_).trans (map_zero _).symm))
      rwa [aeval_rename]
    · obtain ⟨Q, q₀, q⟩ := dim (y' ∘ Fin.castLE l)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((a _ ?_).trans (map_zero _).symm))
      rw [rename_rename]
      exact (hI _).2 q
  obtain ⟨D, w109557, hD⟩ := w763687 o w464246 w729444 (fun P => (hI P).trans (by simp))
    (fun e => x₁ ((hI x).1 e u₀ w407711)) cl hs hy
  clear c
  obtain ⟨w009972, hη⟩ : ∃ w009972, w009972 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q w413276 _ w904834 w261417 using hy.2.1
  have w234395 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (closure (f '' U) ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall w009972 1}) := by
    choose C hC using fun i => w949322 (w413276 (X i)) w009972
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      (isClosed_closure.inter (Metric.isClosed_closedBall.preimage w234395)) fun z hz i _ => ?_
    have := w904834 (X i) z (w098575 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ closure (f '' U), (fun j => eval z (y j)) = w009972 ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (w234395.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (w009972, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have w130284 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) w009972 :=
          ((w058892 (Q g) (w009972, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((w228199 w109557 w009972).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 w009972, η ∈ Metric.ball w009972 (min ε 1) from Metric.ball_mem_nhds w009972 δ0) (w130284.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, w904834 g v w255094, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := w581088 ((w413276 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (w413276 g).natDegree_map])
        obtain ⟨z, w617143, rfl, rfl⟩ := w261417 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨subset_closure (hD z w617143 a), (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm w009972, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ closure (f '' U) | (fun j => eval z (y j)) = w009972}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval w009972)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := w904834 (X i) z (w098575 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((w413276 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ closure (f '' U))
  choose i hi using ne
  obtain ⟨z, w617143, w020316, w209388⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨w617143, w020316⟩⟩)
    (by simp)] at w209388
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) w209388.symm

end w357067.K.w196953
