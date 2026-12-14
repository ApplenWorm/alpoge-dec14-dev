import P.M60988
import P.M92640
import P.M52646
import P.M96908

namespace w242173.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem w497167 (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ w539138 U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : w592318 I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ w539138 U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, w485701⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.w499241 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [w048603]
    exact hP u hu c
  have w098575 : ∀ z ∈ w539138 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, w413276, w565278, w904834, w261417⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := w561499 w413276 w565278
  obtain ⟨u₀, w407711⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ w407711)
  obtain ⟨D₂, D2, w283547⟩ := w485701 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, w407711, 1, (one_smul _ _).symm⟩)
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
      Φ p.1 ∈ w539138 U f} := by
    have w130284 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (w079063 p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(w566942 h).preimage w130284, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, w617143, w020316, w209388⟩ := w261417 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext w020316 w209388
    obtain ⟨u, hu, c, rfl⟩ : z ∈ w539138 U f := inv z w617143 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (w283547 _ w617143 (by simp))
    have := w486420 h hs hu c0 (w657949 _) (w058892 Q _) (by
      rw [w485174]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (w079063 _ p1).differentiableAt
      (fun z hz => w904834 z (w098575 z hz)) (by
        filter_upwards [((w338194 D _).comp (w657949 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (w098575 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, w617143, w020316⟩ := hp p.2.2
    show Φ p.1 ∈ w539138 U f
    rwa [← w020316, inv z (w098575 z w617143) (w020316 ▸ p.2.1)]
  refine ⟨D, w109557, fun z hz e => ?_⟩
  have ne : ∃ z ∈ w539138 U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact w109557 (d1 D ((hI _).2 fun z hz => (w048603 y z D).trans (c z hz)))
  obtain ⟨z₀, w617143, w020316⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, w020316, w904834 z₀ (w098575 z₀ w617143)⟩, by
    show Φ (Ψ z₀) ∈ w539138 U f
    rwa [inv z₀ (w098575 z₀ w617143) w020316]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, w904834 z hz⟩

open Filter Topology in
theorem Cone.w407061 (h : Cone U f) {v : ι → ℂ} (w573381 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ w539138 U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ w539138 U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, w379508 h⟩
  clear_value I
  have w255094 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have w098575 : ∀ z ∈ w539138 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := w137904 I
  obtain ⟨D, w109557, hD⟩ := w497167 h hI hU hy
  obtain ⟨w009972, hη⟩ : ∃ w009972, w009972 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q w413276 _ w904834 w261417 using hy.2.1
  have w234395 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (w539138 U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall w009972 1}) := by
    choose C hC using fun i => w949322 (w413276 (X i)) w009972
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((w566942 h).inter (Metric.isClosed_closedBall.preimage w234395)) fun z hz i _ => ?_
    have := w904834 (X i) z (w098575 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ w539138 U f, (fun j => eval z (y j)) = w009972 ∧ eval z g = eval v g := fun g => by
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
        refine ⟨_, ⟨z, ⟨hD z w617143 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm w009972, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ w539138 U f | (fun j => eval z (y j)) = w009972}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval w009972)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := w904834 (X i) z (w098575 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((w413276 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ w539138 U f)
  choose i hi using ne
  obtain ⟨z, w617143, w020316, w209388⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨w617143, w020316⟩⟩)
    (by simp)] at w209388
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) w209388.symm

end w242173.K
