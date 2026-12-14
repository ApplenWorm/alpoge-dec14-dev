import P.M64817
import P.M58247
import P.M31551

namespace w403962.v310521

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem w587260 (h : w213930 U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ w326691 U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : w033824 I y) :
      ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ w326691 U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, w485701⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.w131308 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [w962937]
    exact hP u hu c
  have w098575 : ∀ z ∈ w326691 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, w413276, w565278, w904834, w261417⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := w300513 w413276 w565278
  obtain ⟨u₀, w407711⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ w407711)
  obtain ⟨D₂, D2, w283547⟩ := w485701 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, w407711, 1, (one_smul _ _).symm⟩)
  choose D₃ G w033410 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have w109557 : D ≠ 0 :=
    hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => w033410 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have w657949 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => w605251 (y j) z).prod
      (w605251 g z)
  have w338194 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (w605251 D _).comp analyticAt_fst
  have w079063 : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (w320681 (G i) p).div (w338194 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (w676254 w413276 w565278 (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ w326691 U f} := by
    have w130284 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (w079063 p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(w699959 h).preimage w130284, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, w617143, w020316, w209388⟩ := w261417 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext w020316 w209388
    obtain ⟨u, hu, c, rfl⟩ : z ∈ w326691 U f := inv z w617143 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (w283547 _ w617143 (by simp))
    have := w963678 h hs hu c0 (w657949 _) (w320681 Q _) (by
      rw [w716500]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (w079063 _ p1).differentiableAt
      (fun z hz => w904834 z (w098575 z hz)) (by
        filter_upwards [((w338194 D _).comp (w657949 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (w098575 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, w617143, w020316⟩ := hp p.2.2
    show Φ p.1 ∈ w326691 U f
    rwa [← w020316, inv z (w098575 z w617143) (w020316 ▸ p.2.1)]
  refine ⟨D, w109557, fun z hz e => ?_⟩
  have ne : ∃ z ∈ w326691 U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact w109557 (d1 D ((hI _).2 fun z hz => (w962937 y z D).trans (c z hz)))
  obtain ⟨z₀, w617143, w020316⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, w020316, w904834 z₀ (w098575 z₀ w617143)⟩, by
    show Φ (Ψ z₀) ∈ w326691 U f
    rwa [inv z₀ (w098575 z₀ w617143) w020316]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, w904834 z hz⟩

open Filter Topology in
theorem w213930.w889727 (h : w213930 U f) {v : ι → ℂ} (w470408 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ w326691 U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ w326691 U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, w447680 h⟩
  clear_value I
  have w255094 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have w098575 : ∀ z ∈ w326691 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := w550600 I
  obtain ⟨D, w109557, hD⟩ := w587260 h hI hU hy
  obtain ⟨w009972, hη⟩ : ∃ w009972, w009972 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q w413276 _ w904834 w261417 using hy.2.1
  have w234395 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (w326691 U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall w009972 1}) := by
    choose C hC using fun i => w472801 (w413276 (X i)) w009972
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((w699959 h).inter (Metric.isClosed_closedBall.preimage w234395)) fun z hz i _ => ?_
    have := w904834 (X i) z (w098575 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ w326691 U f, (fun j => eval z (y j)) = w009972 ∧ eval z g = eval v g :=
    fun g => by
    obtain ⟨z, hz, e⟩ :=
      (cp.image (w234395.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (w009972, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have w130284 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) w009972 :=
          ((w320681 (Q g) (w009972, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((w834890 w109557 w009972).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 w009972, η ∈ Metric.ball w009972 (min ε 1) from Metric.ball_mem_nhds w009972 δ0)
            (w130284.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, w904834 g v w255094, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ :=
          w996921 ((w413276 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (w413276 g).natDegree_map])
        obtain ⟨z, w617143, rfl, rfl⟩ := w261417 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z w617143 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm w009972, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ w326691 U f | (fun j => eval z (y j)) = w009972}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval w009972)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := w904834 (X i) z (w098575 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((w413276 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ w326691 U f)
  choose i hi using ne
  obtain ⟨z, w617143, w020316, w209388⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨w617143, w020316⟩⟩)
    (by simp)] at w209388
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) w209388.symm

end w403962.v310521

section
open w403962.v227629
namespace w403962.v310521

open MvPolynomial

abbrev w638823 : Type := integralClosure ℤ w456366

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J : Type}
  [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {U : Set E} {f : ∀ j, E → ι j → ℂ}

theorem w145551 {A : Type} [Field A] {σ : Type} [Finite σ] {α : Type} (e : A →+* ℂ)
    (p : α → σ → ℂ) (W : Set α) : ∃ S : Finset (MvPolynomial σ A), ∀ x : σ → ℂ,
      (∀ m ∈ S, eval₂ e x m = 0) ↔
        ∀ m : MvPolynomial σ A, (∀ a ∈ W, eval₂ e (p a) m = 0) → eval₂ e x m = 0 := by
  let I : Ideal (MvPolynomial σ A) :=
    { carrier := {m | ∀ a ∈ W, eval₂ e (p a) m = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [eval₂_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c m hm u hu => by rw [smul_eq_mul, eval₂_mul, hm u hu, mul_zero] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  refine ⟨S, fun x => ⟨fun h m hm => ?_, fun h m hm => h m ?_⟩⟩
  · have : I ≤ RingHom.ker (eval₂Hom e x) := by
      rw [← hS]
      exact Submodule.span_le.2 fun m hm => h m hm
    exact this hm
  · have : m ∈ I := hS ▸ Submodule.subset_span hm
    exact this

theorem w858401 {F Ω σ β : Type} [Field F] [Field Ω] [Algebra F Ω]
    (B : Module.Basis β F Ω)
    (m : MvPolynomial σ Ω) : ∃ g : β →₀ MvPolynomial σ F, ∀ x : σ → Ω,
      eval x m = g.sum fun b p => eval₂ (algebraMap F Ω) x p * B b := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨(B.repr a).mapRange (monomial d) (by simp), fun x => ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp), eval_monomial]
    conv_lhs => rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [eval₂_monomial, Algebra.smul_def]
    ring
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨g + g', fun x => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [eval₂_add, add_mul]), map_add, hg, hg']

theorem w177949 {F Ω σ : Type} [Field F] [Field Ω] (e : F →+* Ω)
    (m : MvPolynomial σ Ω) :
    ∃ S : Finset (MvPolynomial σ F), (∀ x : σ → Ω, (∀ p ∈ S, eval₂ e x p = 0) → eval x m = 0) ∧
      ∀ w : σ → F, eval (fun i => e (w i)) m = 0 → ∀ p ∈ S, eval w p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace F Ω
  obtain ⟨g, hg⟩ := w858401 B m
  refine ⟨g.support.image g, fun x hx => ?_, fun w hw p hp => ?_⟩
  · rw [hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := hx _ (Finset.mem_image_of_mem g hb)
    exact mul_eq_zero_of_left this _
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    refine linearIndependent_iff'.1 B.linearIndependent g.support (fun b => eval w (g b)) ?_ b hb
    rw [← hw, hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact eval₂_comp e w (g b)

theorem w766100 {σ : Type} (m : MvPolynomial σ w456366) :
    ∃ (N : ℤ) (m' : MvPolynomial σ w638823),
    N ≠ 0 ∧ map (algebraMap w638823 w456366) m' = C (N : w456366) * m := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    have ha : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ w456366).2
        ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a)
    obtain ⟨N, hN, hi⟩ := ha.exists_integral_multiple
    refine ⟨N, monomial d ⟨N • a, hi⟩, hN, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    exact zsmul_eq_mul a N
  | add p q hp hq =>
    obtain ⟨N, m, hN, hm⟩ := hp
    obtain ⟨N', m', hN', hm'⟩ := hq
    refine ⟨N * N', C (N' : w638823) * m + C (N : w638823) * m', mul_ne_zero hN hN', ?_⟩
    simp only [map_add, map_mul, hm, hm', map_intCast, Int.cast_mul]
    ring

theorem w368628 {σ : Type} {A : Type} [CommRing A] (e : A →+* ℂ) {g : σ → E → ℂ}
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) (m : MvPolynomial σ A) :
    AnalyticOnNhd ℂ (fun u => eval₂ e (fun i => g i u) m) U := by
  induction m using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hg i)

omit [∀ j, Fintype (ι j)] in
theorem w684803 [DecidableEq J] (P : ∀ j, ι j → ℂ) (x : ∀ j, ι j) (j : J) (i : ι j) :
    ∏ k, P k (Function.update x j i k) = P j i * ∏ k ∈ Finset.univ.erase j, P k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [FiniteDimensional ℂ E] [Fintype J] in
theorem w095822 {j : J} (h : AnalyticOnNhd ℂ (f j) U) (i : ι j) :
    AnalyticOnNhd ℂ (fun u => f j u i) U :=
  fun u hu => analyticAt_pi_iff.1 (h u hu) i

theorem w091119 [DecidableEq J] (h : w518533 U f) :
    w213930 U fun u (x : ∀ j, ι j) => ∏ j, f j u (x j) where
  isOpen := h.isOpen
  conn := h.conn
  w464246 := fun u hu => analyticAt_pi_iff.2 fun x =>
    Finset.analyticAt_fun_prod _ fun j _ => w095822 (h.w464246 j) _ u hu
  ne := fun u hu h0 => by
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    exact Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
  w115587 := by
    obtain ⟨K, hK, hU, hc⟩ := h.w115587
    refine ⟨K, hK, hU, fun u hu => ?_⟩
    obtain ⟨k, hk, hc⟩ := hc u hu
    choose c hc using hc
    refine ⟨k, hk, ∏ j, c j, funext fun x => ?_⟩
    simp [hc, Finset.prod_mul_distrib]
  w729444 := fun u hu t c hc => by
    refine h.w729444 u hu t fun j => ?_
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    set g : E → ℂ := fun u => ∏ k ∈ Finset.univ.erase j, f k u (x k) with hg
    have hg0 : g u ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hgd : DifferentiableAt ℂ g u :=
      (Finset.analyticAt_fun_prod _ fun k _ =>
        w095822 (h.w464246 k) _ u hu).differentiableAt
    have hF : ∀ y : ∀ j, ι j, DifferentiableAt ℂ (fun u => ∏ j, f j u (y j)) u := fun y =>
      (Finset.analyticAt_fun_prod _ fun k _ =>
        w095822 (h.w464246 k) _ u hu).differentiableAt
    have hf : ∀ i, DifferentiableAt ℂ (fun u => f j u i) u := fun i =>
      (w095822 (h.w464246 j) i u hu).differentiableAt
    refine ⟨c - fderiv ℂ g u t / g u, funext fun i => ?_⟩
    have h1 := congrFun hc (Function.update x j i)
    rw [fderiv_pi hF] at h1
    simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (fun u => ∏ k, f k u (Function.update x j i k)) = fun u => f j u i * g u :=
      funext fun u => w684803 (fun k => f k u) x j i
    have h3 := w684803 (fun k => f k u) x j i
    have h4 : fderiv ℂ (f j) u t i = fderiv ℂ (fun u => f j u i) u t := by
      have := fderiv_pi hf
      exact congrFun (congrArg (fun L : E →L[ℂ] ι j → ℂ => L t) this) i
    rw [h2, h3, fderiv_fun_mul (hf i) hgd] at h1
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    rw [h4, Pi.smul_apply, smul_eq_mul]
    change _ = c * (_ * g u) at h1
    field_simp
    linear_combination h1

theorem w518533.w777818 (h : w518533 U f) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ),
    ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w950495 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  classical
  obtain ⟨S, hS⟩ := w145551 (RingHom.id ℂ)
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  refine ⟨S, fun P hP => ⟨fun hM => ?_, ?_⟩⟩
  · choose x hx using fun j => Function.ne_iff.1 (hP j)
    have w573381 : (fun y : ∀ j, ι j => ∏ j, P j (y j)) ≠ 0 := fun h0 =>
      Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
    have key : ∀ (z : (Σ j, ι j) → ℂ) (Q : MvPolynomial (∀ j, ι j) ℂ),
        eval₂ (RingHom.id ℂ) z (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q) =
          eval (fun y => ∏ j, z ⟨j, y j⟩) Q := fun z Q => by
      have := eval₂Hom_bind₁ (RingHom.id ℂ) z (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q
      simp only [map_prod, eval₂Hom_X'] at this
      exact this
    obtain ⟨u, hu, c, hc⟩ := (w091119 h).w889727 w573381 fun Q hQ => by
      have := (hS _).1 (hM fun _ => 1) (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q)
        fun a ha => by
          rw [key, ← hQ a.1 ha (∏ j, a.2 j)]
          congr 2
          funext y
          simp [Finset.prod_mul_distrib]
      rw [key] at this
      simpa using this
    refine ⟨u, hu, fun j => ⟨c * (∏ k ∈ Finset.univ.erase j, f k u (x k)) /
      ∏ k ∈ Finset.univ.erase j, P k (x k), funext fun i => ?_⟩⟩
    have h0 : ∏ k ∈ Finset.univ.erase j, P k (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h1 := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [w684803 P, w684803 fun k => f k u] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

theorem w518533.w335576 {K : Type} [Fintype K] {κ : K → Type} [∀ k,
    Fintype (κ k)]
    {g : ∀ k, E → κ k → ℂ} (h : w518533 U g) (w464246 : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0) (w115587 : ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ u ∈ U, ∃ x ∈ C,
      (∀ j, ∃ c : ℂ, f j u = c • f j x) ∧ ∀ k, ∃ c : ℂ, g k u = c • g k x) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w950495 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  let _ : ∀ x : J ⊕ K, Fintype (Sum.elim ι κ x) := fun x =>
    Sum.rec (motive := fun x => Fintype (Sum.elim ι κ x)) (fun j => inferInstanceAs (Fintype (ι j)))
      (fun k => inferInstanceAs (Fintype (κ k))) x
  have H : w518533 U (Sum.rec (motive := fun x => E → Sum.elim ι κ x → ℂ) f g) :=
    { isOpen := h.isOpen
      conn := h.conn
      w464246 := fun x => by
        cases x with
        | inl j => exact w464246 j
        | inr k => exact h.w464246 k
      ne := fun u hu x => by
        cases x with
        | inl j => exact ne u hu j
        | inr k => exact h.ne u hu k
      w115587 := by
        obtain ⟨C, hC, hU, hc⟩ := w115587
        refine ⟨C, hC, hU, fun u hu => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hc u hu
        refine ⟨y, hy, fun x => ?_⟩
        cases x with
        | inl j => exact h1 j
        | inr k => exact h2 k
      w729444 := fun u hu t ht => h.w729444 u hu t fun k => ht (.inr k) }
  obtain ⟨S, hS⟩ := H.w777818
  obtain ⟨S', hS'⟩ := w950495.w381583 S
  refine ⟨S', fun P hP => ?_⟩
  rw [hS' ℂ (RingHom.id ℂ) P]
  constructor
  · rintro ⟨Q, hQ, hM⟩
    obtain ⟨u, hu, hc⟩ := (hS _ fun x => by
      cases x with
      | inl j => exact hP j
      | inr k => exact hQ k).1 hM
    exact ⟨u, hu, fun j => hc (.inl j)⟩
  · rintro ⟨u, hu, hc⟩
    refine ⟨fun k => g k u, h.ne u hu, (hS _ fun x => ?_).2 ⟨u, hu, fun x => ?_⟩⟩
    · cases x with
      | inl j => exact hP j
      | inr k => exact h.ne u hu k
    · cases x with
      | inl j => exact hc j
      | inr k => exact ⟨1, (one_smul ℂ (g k u)).symm⟩

theorem w950495.w357212 (w464246 : ∀ j,
    AnalyticOnNhd ℂ (f j) U) (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0)
    {S : Finset (MvPolynomial (Σ j, ι j) ℂ)} (h : ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w950495 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u))
    (e : w456366 →+* ℂ) {T : Set E} (hT : T ⊆ U)
    (hd : ∀ g : E → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ T, g u = 0) → ∀ u ∈ U, g u = 0)
    (ha : ∀ u ∈ T, ∀ j, ∃ (c : ℂ) (w : ι j → w456366), f j u = c • fun i => e (w i)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) w638823), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (w950495 (e.comp (algebraMap w638823 w456366)) S' P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ,
        P j = c • f j u) := by
  classical
  obtain ⟨S₀, hS⟩ := w145551 e
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  choose N r hN hr using fun m : MvPolynomial (Σ j, ι j) w456366 => w766100 m
  have w512847 : ∀ P : ∀ j, ι j → ℂ, w950495 (e.comp (algebraMap w638823 w456366))
    (S₀.image r) P ↔ w950495 e S₀ P := by
    intro P
    refine forall_congr' fun c => ?_
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun m _ => ?_
    rw [← eval₂_map, hr, eval₂_mul, eval₂_C, map_intCast]
    simp [hN m]
  refine ⟨S₀.image r, fun P hP => ?_⟩
  rw [w512847]
  constructor
  · intro hM
    refine (h P hP).1 fun c m hm => ?_
    obtain ⟨R, hR, hR'⟩ := w177949 e m
    refine hR _ fun p hp => (hS _).1 (hM c) p fun a ha' => ?_
    refine hd _ (w368628 e (g := fun (x : Σ j, ι j) u => a.2 x.1 * f x.1 u x.2)
      (fun x => analyticOnNhd_const.mul (w095822 (w464246 x.1) x.2)) p) (fun u hu =>
        ?_) a.1 ha'
    choose b w hw using ha u hu
    have hb : ∀ j, b j ≠ 0 := fun j h0 => ne u (hT hu) j (by rw [hw, h0, zero_smul])
    have h1 : w950495 (RingHom.id ℂ) S fun j => f j u :=
      (h _ (ne u (hT hu))).2 ⟨u, hT hu, fun j => ⟨1, (one_smul _ _).symm⟩⟩
    have h2 : w950495 (RingHom.id w456366) R w := fun d q hq => by
      refine hR' (fun x => d x.1 * w x.1 x.2) ?_ q hq
      have := h1 (fun j => e (d j) / b j) m hm
      rw [← this]
      change eval₂ (RingHom.id ℂ) _ m = _
      congr 1
      funext x
      have := hb x.1
      simp only [hw, Pi.smul_apply, smul_eq_mul, map_mul]
      field_simp
    have h3 := (w950495.map e).2 h2 (fun j => a.2 j * b j) p hp
    simpa [hw, mul_assoc] using h3
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

end w403962.v310521

end
