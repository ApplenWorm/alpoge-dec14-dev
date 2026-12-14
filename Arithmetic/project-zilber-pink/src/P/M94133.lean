import P.M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w581521.v783488
open w810138.w468798 w228282.w468798

private lemma w402091 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : w634623 P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [w634623, Polynomial.eval_map]

private lemma w654206 {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    w634623 (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = w634623 P (fun i => w (.inl i)) y := by
  simp only [w634623, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma w302063 {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : w073487 D (fun w i => a w (.inl i)) φ) : w073487 D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [w654206]
    exact hz w hw

private lemma w531841 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : w634623 P w y = 0) : w634623 R w y = 0 := by
  rw [w402091] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma w555567 {d ι : Type} (Q : w273579 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma w783964 {d ι : Type} (Q : w273579 d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : w634623 (Q.P j) w y = 0) :
    w634623 (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [w402091] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def w273579.comp {d ι κ : Type} (Q : w273579 d ι) (f : κ → ι) : w273579 d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma w228349 {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, w531691 u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨w026888, hua, w820797⟩ : ∃ w026888 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a w026888) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) w026888 :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha w026888 hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne w820797).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball w026888 r, a u i0 = a w026888 i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w026888 r).isPreconnected
      (fun v w573381 => ((analyticAt_pi_iff.1 (ha v (hball v w573381).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v w573381 => hc v (hball v w573381).2 (hball v w573381).1) hu (mem_ball_self hr)
  have h0 := hG w026888 hua (MvPolynomial.X i0 - MvPolynomial.C (a w026888 i0)) (by
    filter_upwards [ball_mem_nhds w026888 hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a w026888 i0 + 1) h0
  simp at h1

theorem w707101 : w735134 := by
  intro w819175 hN1 w803316 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : w612121 g ⊕ (m ⊕ w768082 g × w768082 g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, w073487 (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact w302063 (hP.w978944 p)
    · exact w302063 (hP.w846424 j)
    · exact hP.w944036 e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := w803316 (d1 ⊕ d2) (w612121 g ⊕ (m ⊕ w768082 g × w768082 g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, w634623 (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    w531841 (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, w531691 u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.w513605 hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, w420040, w110546⟩ :=
    w228349 hP.pos hP.w513605 hG Q.ne (.inl i0)
  have w432456 : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), w634623 (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), w634623 (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    w819175 (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (w783964 Q j w420040 (hQz j u1 hu1))
  choose y w837999 _ hyz w003997 using w432456
  have w000881 : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ w634623 (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne w420040).and
      (Filter.eventually_all.2 fun j => (w837999 j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have w882616 : ContinuousAt α u1 := (hP.w408794 u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp w882616
    · exact ((analyticAt_pi_iff.1 (U.w464246 _ (C.sub hW))) j).continuousAt.comp w882616
    · have w568790 : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [w591428.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.w835628 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.w681595 e.1 e.2 _ (C.sub hW)).continuousAt
      exact w568790.comp w882616
  have w107972 : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.w513605 u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (w003997 j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.w513605 u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.w513605 u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne w110546).and (Filter.eventually_all.2 w107972)))
  obtain ⟨δ, hδ, w341122⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := w273579.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    w656176 := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    w754461 :=
      { w575932 := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        w464246 := fun u hu => hP.w513605 u (w341122 u hu).1
        maps := fun u hu => (w341122 u hu).2.1
        ind := fun u hu => hG u (w341122 u hu).1 }
    sub := fun u hu => (w341122 u hu).1
    w754151 := fun u hu => ⟨i0, (w341122 u hu).2.2.1⟩
    w484214 := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    w004171 := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    w779332 := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    w395416 := fun p => ⟨Q.P (.inl p), w555567 Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    w228561 := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (w341122 u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end w581521.v783488
