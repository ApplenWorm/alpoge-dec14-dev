import P.M42851
import P.M77099
import P.M20186

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.M
open w581521.w380013 w581521.w380013.w559729 w581521.L Matrix Topology Filter MvPolynomial
open w964983.P (w902096)

variable {D : w063846} {w915899 : D.v410370} {s : w681938} {M k κ : ℕ} {f f' : w295602 D.n ℝ → ℂ} {w : ℂ → w295602 D.n ℝ} {ε : ℝ}
theorem w186267 (a : D.w387038 M k f) (b : D.w387038 M κ f') : D.w387038 M (k + κ) fun x => f x * f' x :=
  ⟨(w902096 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem w638585 (a : D.w387038 M k f) (n : ℕ) : D.w387038 M (k * n) fun x => f x ^ n :=
  ⟨(w902096 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem w162713 {ι : Type} {θ : w295602 D.n ℝ → ι → ℂ} (w : v568754.w654877 D M θ k) (i : ι) : D.w387038 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem w912113 (h : k ∣ M) : D.w499190 M ≤ D.w499190 k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem w354640 {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem w527697 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem w834695 (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.w414667) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem w069381 (w387437 : w314186) {E : w196953 s D} {y Z} (h : v071449 s E 0 y) (l : w433119 s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(w387437 D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((w387437 D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem w128290 {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : w897359 s t B ψ Z)
    (σ : ℂ →+* ℂ) : w897359 s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := w384863 a (PowerSeries.map σ)
    rw [Matrix.map_mul, (w113447 (s := s) PowerSeries.C).w477719] at this
    simpa [Function.comp_def] using this
  · rw [← w600122]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem v485831 {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → w964983} {a a' : w964983}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom v015092 r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (v015092.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom v015092 r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [w244862]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (v015092.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (w452243 a)).trans (o.symm.trans (w452243 a').symm))))) ?_
  · rw [t, (v278325 (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (v278325 (b := 0)).2 (h'.mono fun z ⟨v, c, w456038, w475049, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, w475049, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [w456038]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (w452243 _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem w255782 (w387437 : w314186) (w945699 : w007593) (w095070 : w288750) (m0 : w234091.v132643) : w127046 := by
  intro D w915899 s K N g x y E σ u M S Z w w' w996693 M0 w654583 h w986635 sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := w673130 w387437 D w915899 s K N g x y E _ w h l
  obtain ⟨ψ', w747348, w583709, w462446, t'⟩ := w673130 w387437 D w915899 s K N g x y E _ w' h l'
  obtain rfl := w068744 D w915899 s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((w986635 r).trans (w747348 r).symm))
    (fun c => by simp [a2, w583709, w986635]) (w128290 a3 σ) w462446
  obtain ⟨w579066, ε, e0, b⟩ := w069381 w387437 (w009536 h) l
  obtain ⟨w565384, ε', w235375, b'⟩ := w069381 w387437 (w009536 h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have w884653 := Metric.mem_ball_self (x := (0 : ℂ)) w235375
  have B := (w915899.base M M0 w654583).1
  obtain ⟨k, wt⟩ : ∃ k, v568754.w654877 D 3 (w915899.θ 3) k := (w915899.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨w450000, full⟩⟩ := B.full
  · exact absurd w450000 (lt_irrefl 0)
  have θ : D.w387038 M k fun x => w915899.θ 3 x g.i := ⟨(w162713 wt _).1, fun γ c => (w162713 wt _).2 γ (w912113 w654583 c)⟩
  obtain ⟨A, -, li⟩ := w915899.lin M σ y y u M0 w654583 mk
  have w731930 : ∀ x x', w915899.w202300 σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ w915899.θ M x') (map σ Q) = c ^ n * σ (eval (w915899.θ M x) Q)) ∧ (w915899.θ 3 x' g.i ≠ 0 → w915899.θ 3 x g.i ≠ 0) ∧
      ∀ j, w810138.F.v343061 (w915899.θ 3) g.i x' j = σ (w810138.F.v343061 (w915899.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (w915899.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (w915899.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact w527697 o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [w810138.F.v343061, e, mul_div_mul_left _ _ n]⟩
  have w464246 := w354640 (F := fun z => w915899.θ M (w' z)) (fun j => w834695 b' (B.w499379 j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (w234091.w964141 w915899) σ y y u mk).1
  choose! β hβ using fun x' m => (((w915899.lin M _ _ _ _ M0 w654583 mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : w915899.w202300 σ u M x x')
  have n := (w724622 h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ w915899.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((w834695 b θ.1 0 z0).continuousAt.eventually_ne (w579066 ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, w915899.w202300 σ u M (β (w' z)) (w' z) ∧ w915899.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((w834695 b' θ.1 0 w884653).continuousAt.eventually_ne (w565384 ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (w731930 _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have w580876 : w915899.w202300 σ u M y (w' 0) := ⟨u, w565384.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (w095070 D M _ _ _ M0 w654583 B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 w235375) fun z m => ⟨_, ⟨(w731930 _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := w945699 D w915899 k M ((e + 1) * j) _ g.i w996693 wt M0 w654583
    (mul_comm k _ ▸ w638585 ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (w009536 h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have w455305 : ∀ G, D.w387038 M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * w915899.θ 3 y g.i ^ (m' * e) = eval (w915899.θ M y) Q := fun G a => (full _ _).1 (by
    convert w186267 a (w638585 θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, w087246, w105579⟩ := w455305 _ (w638585 θ m')
  have key : ∀ i, ∃ a a' : w964983, (∀ z, ev z a = G i (w z) / w915899.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / w915899.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, w358612, w862949⟩ := w455305 _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', w915899.w202300 σ u M x x' → w915899.θ 3 x g.i ≠ 0 → eval (A *ᵥ w915899.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ w915899.θ M x') (map σ Q) / eval (A *ᵥ w915899.θ M x') (map σ Q₀) = σ (G i x / w915899.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := w731930 x x' a
      rw [d _ _ w087246, d _ _ w358612, ← w105579 x q, ← w862949 x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (w834695 b (g2 i).1.1 0 z0).fun_div ((w834695 b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (w579066 ▸ n :))
    have ha' := (w464246 (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 w884653).fun_div
      (w464246 (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 w884653) (val _ _ w580876 n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, v485831 (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (w587845 (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (w587845 (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (w731930 _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (w731930 _ _ k.1).1 k.2⟩, by subst w579066; exact (val _ _ w580876 n).2, by subst w579066; exact r2]
  choose a a' w456038 w475049 w303567 using key
  have := v278325.1 ((w303567 true).symm.trans ((congrArg _ (v278325.2 (hS.mono fun z c => by
    rw [w456038, w456038, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (w303567 false)))
  obtain ⟨c, c0, d⟩ := (w731930 _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((w464246 (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected w884653 ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, w475049 true, w475049 false, v'] with z e1 e2 w694113 ⟨w033666, w574061⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := w731930 _ _ w033666
  rw [e2, w694113, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ w574061), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ w574061)), map_zero, mul_zero]; rfl

end w581521.w438664.M
