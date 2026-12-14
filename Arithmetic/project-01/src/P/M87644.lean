import P.M39739
import P.M23399
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185
namespace w038967
variable {m n r N : ℕ}

theorem v957874 (B : E n →L[ℂ] E n) (w : E n) (b : Fin n) : B w b = ∑ k, w k * B (Pi.single k 1) b := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [map_sum, Finset.sum_apply]

theorem w683382 (A : Fin r → E (r * n) →L[ℂ] E n) (B : Fin r → E n →L[ℂ] E n) (D : E (r * n) →L[ℝ] E (r * n))
    (hD : ∀ w, D w = v569708 fun i => A i w) :
    (Matrix.of fun a b : Fin r × Fin n => B b.1 (A b.1 (Pi.single (finProdFinEquiv a) 1)) b.2).det =
      (∏ i, (Matrix.of fun a b => B i (Pi.single a 1) b).det) * (v511422 D).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm (Fin r) (Fin n)) (blockDiagonal _),
    ← det_transpose (v511422 D), ← det_submatrix_equiv_self finProdFinEquiv (v511422 D)ᵀ, mul_comm (_ : ℂ), ← det_mul]
  congr 1
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1, of_apply, v957874]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [v511422, hD, v569708, blockDiagonal_apply, -finProdFinEquiv_symm_apply]
  · intro i _ h
    simp [blockDiagonal_apply, h]
  · simp

theorem w999749 {τ : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAt ℂ (τ i) y) (w : E (r * n)) :
    fderiv ℝ (fun y => v569708 fun i => τ i y) y w = v569708 fun i => fderiv ℂ (τ i) y w := by
  have d : HasFDerivAt (fun y => v569708 fun i => τ i y) _ y := hasFDerivAt_pi.2 fun a =>
    hasFDerivAt_pi'.1 ((h (finProdFinEquiv.symm a).1).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      (finProdFinEquiv.symm a).2
  rw [d.fderiv]
  rfl

theorem w006337 {F : E m → E N} {τ : E m → E n} {κ : E n → E n} {y : E m} {j : Fin N} {b : Fin n} (w020604 : AnalyticAt ℂ F y)
    (w698502 : AnalyticAt ℂ τ y) (w035295 : AnalyticAt ℂ κ (τ y)) (e : ∀ᶠ z in 𝓝 y, F z j = κ (τ z) b) (k : Fin m) :
    v078156 F y k j = fderiv ℂ κ (τ y) (fderiv ℂ τ y (Pi.single k 1)) b :=
  congrArg (· (Pi.single k 1)) ((hasFDerivAt_pi'.1 w020604.differentiableAt.hasFDerivAt j).unique
    ((hasFDerivAt_pi'.1 (w035295.differentiableAt.hasFDerivAt.comp y w698502.differentiableAt.hasFDerivAt) b).congr_of_eventuallyEq e))

theorem w547979 (g : w427199 N) {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (j : Fin N) :
    AnalyticAt ℂ (fun z => (g *ᵥ p z) j) y :=
  analyticAt_pi_iff.1 (((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp h) j

theorem w468006 {p : E n → E N} {y : E n} (h : AnalyticAt ℂ p y) (f : w704041 N) : AnalyticAt ℂ (fun z => eval (p z) f) y :=
  AnalyticAt.comp (g := fun x => eval x f) (AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)) h

end w038967

open w038967 in
theorem w773506 : w042025 → w439796 → w132432 → w185333 := by
  intro o t1 w066881 σ J J' G G' P Z ε hP pj G₁ X ε₁ g Ω w536379 w586492 hg w976298
  obtain ⟨⟨e, he⟩, hl⟩ := w066881 σ J J' G G' P Z ε hP pj g⁻¹ (isUnit_nonsing_inv_det g (Ne.isUnit w586492)).ne_zero
  obtain ⟨w239942, w667311⟩ := hl e he
  have gg : ∀ x, g *ᵥ (g⁻¹ *ᵥ x) = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit w586492), one_mulVec]
  have ex : ∀ i z, ∃ x, ε₁ x = e i z := fun i z => by
    obtain ⟨x, m, r⟩ := pj.lines.2.le ⟨z, rfl⟩
    obtain ⟨⟨β, b⟩, h⟩ := hP.w715738 ℂ (RingHom.id ℂ) x ((o.w453604 _ _ _ _).1.2 m)
    refine w536379.lines.2.ge ⟨_, (hg _).2 ?_, (he x m β z i b r.symm).symm⟩
    rw [gg]
    exact (o.w453604 _ _ _ _).1.1 ((h β b).1 i)
  choose ψ hψ using ex
  obtain rfl : (fun i z => ε₁ (ψ i z)) = e := funext fun i => funext (hψ i)
  have w488929 : ∀ i, Continuous (ψ i) := fun i => w536379.lines.1.continuous_iff.2 (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨c, q, -, m, h⟩ := w239942 i z
    have h0 := h.self_of_nhds
    have : ContinuousAt (fun x => w314679 (q (c x))) z := ContinuousAt.comp (g := w314679) (f := fun x => q (c x))
      ((o.w453604 _ J G _).2.2.2.1 h0.2.1).1 (ContinuousAt.comp (g := q) h0.1.continuousAt (c.continuousAt m))
    refine this.congr ?_
    filter_upwards [(c.continuousAt m).eventually h, c.open_source.mem_nhds m] with x a b
    rw [a.2.2, c.left_inv b]
    rfl)
  refine ⟨ψ, he, w488929, fun z => ?_⟩
  obtain ⟨c, p₀, hc, hp⟩ : ∃ (c : w289150 (σ.r * σ.n) Z.M), ∃ p₀, w660551 c ∧ w478944 G' ε c p₀ z :=
    ((pj.w499379 _).1 (Z.w499379 z) z (mem_chart_source _ z)).elim fun p h => ⟨_, p, Z.w499379 z, h⟩
  have ex : ∀ i, ∃ (c' : w289150 σ.n X.M), ∃ p₁, w660551 c' ∧ w478944 G₁ ε₁ c' p₁ (ψ i z) := fun i =>
    ((w536379.w499379 _).1 (X.w499379 (ψ i z)) _ (mem_chart_source _ _)).elim fun p h => ⟨_, p, X.w499379 _, h⟩
  choose c' p₁ hc' hp₁ using ex
  have h0 := hp.2.self_of_nhds
  obtain ⟨β, hβ⟩ : ∃ β, eval (p₀ (c z)) (P.h β) ≠ 0 := (hP.w715738 ℂ (RingHom.id ℂ) _ ((o.w453604 _ _ _ _).1.2 h0.2.1)).1
  have w766643 := (w468006 h0.1.1 (P.h β)).continuousAt.eventually_ne hβ
  let κ : Fin σ.r → E σ.n → E σ.n := fun i u b => (g *ᵥ p₁ i u) (σ.S β i b) / (g *ᵥ p₁ i u) (σ.l β i)
  have k : ∀ i, AnalyticAt ℂ (w910573 (ψ i) c (c' i)) (c z) ∧ AnalyticAt ℂ (κ i) (w910573 (ψ i) c (c' i) (c z)) ∧
      ∀ᶠ y in 𝓝 (c z), ∀ b, P.v749107 (RingHom.id ℂ) β (p₀ y) i (σ.S β i b) = κ i (w910573 (ψ i) c (c' i) y) b := fun i => by
    have w416359 : w910573 (ψ i) c (c' i) (c z) = c' i (ψ i z) := congrArg (fun x => c' i (ψ i x)) (c.left_inv hp.1)
    have w130284 : Tendsto (fun y => ψ i (c.symm y)) (𝓝 (c z)) (𝓝 (ψ i z)) :=
      (w488929 i).continuousAt.tendsto.comp (c.tendsto_symm hp.1)
    have w735969 : Tendsto (w910573 (ψ i) c (c' i)) (𝓝 (c z)) (𝓝 (c' i (ψ i z))) :=
      ((c' i).continuousAt (hp₁ i).1).tendsto.comp w130284
    have im : w566318 (p₁ i) (w910573 (ψ i) c (c' i) (c z)) := by
      rw [w416359]
      exact (hp₁ i).2.self_of_nhds.1
    have hq := (w667311 c p₀ z β i hc hp hβ).2.2
    obtain ⟨w698502, s, -, w410163⟩ := (o.w237851 _ _ _ (p₁ i) _ _ _ im hq.self_of_nhds.1).1 (by rw [ContinuousAt, w416359]; exact w735969)
      hq.self_of_nhds.2.1 (by
        filter_upwards [hq, w735969.eventually (hp₁ i).2, w130284.eventually ((c' i).open_source.mem_nhds (hp₁ i).1)] with y a b l
        exact a.2.2.trans (b.2.2.1.trans (congrArg ε₁ ((c' i).left_inv l))).symm)
    have e2 : ∀ᶠ y in 𝓝 (c z), s y * (g *ᵥ p₁ i (w910573 (ψ i) c (c' i) y)) (σ.l β i) = 1 ∧
        ∀ j, P.v749107 (RingHom.id ℂ) β (p₀ y) i j = s y * (g *ᵥ p₁ i (w910573 (ψ i) c (c' i) y)) j := by
      filter_upwards [w410163, w766643] with y a b
      have t := congrArg (g *ᵥ ·) a.2
      simp only [gg, mulVec_smul] at t
      refine ⟨(congrFun t _).symm.trans ?_, congrFun t⟩
      rw [w689945.v749107, ((hP.hom β).2.2 i).1]
      exact div_self b
    refine ⟨w698502, analyticAt_pi_iff.2 fun b => (w547979 g im.1 _).div (w547979 g im.1 _)
      (right_ne_zero_of_mul_eq_one e2.self_of_nhds.1), e2.mono fun y a b => ?_⟩
    rw [a.2, eq_inv_of_mul_eq_one_left a.1, inv_mul_eq_div]
  refine ⟨c, c', fun y => eval (p₀ y) (P.u β) / eval (p₀ y) (P.h β) *
    ∏ i, (Matrix.of fun a b => fderiv ℂ (κ i) (w910573 (ψ i) c (c' i) y) (Pi.single a 1) b).det, hc, hp.1,
    (AnalyticAt.eventually_analyticAt ?_).mono fun _ h => h.differentiableAt,
    fun i => ⟨hc' i, (hp₁ i).1, (k i).1.eventually_analyticAt.mono fun _ h => h.differentiableAt⟩, ?_⟩
  · refine ((w468006 h0.1.1 _).div (w468006 h0.1.1 _) hβ).mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    refine (w214124.w657422 (k := ω) fun a b => AnalyticAt.contDiffAt ?_).analyticAt
    exact analyticAt_pi_iff.1 (AnalyticAt.comp (g := fun u => v078156 (κ i) u a) (w214124.w789574 (k i).2.1 a) (k i).1) b
  · filter_upwards [((o.w778853 _ _ 0 _ _ G' ε c c p₀ p₀ z).1 hp).2, c.eventually_right_inverse' hp.1, w766643, hp.2,
      eventually_all.2 fun i => (k i).1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).1.continuousAt.eventually (k i).2.1.eventually_analyticAt,
      eventually_all.2 fun i => (k i).2.2.eventually_nhds] with y a b h1 h2 h3 h4 h5
    have t := w976298.2 c p₀ _ β hc a (by rw [b]; exact h1)
    rw [b] at t
    obtain ⟨u1, w780697⟩ := (t1 σ J J' G G' P Z ε hP pj).2.2 p₀ y β h2.1.1 h1
    rw [t, w780697, mul_assoc, ← w683382 _ _ _ (w999749 h3)]
    congr 2
    ext a b
    exact w006337 (u1 b.1) (h3 b.1) (h4 b.1) ((h5 b.1).mono fun _ h => h b.2) _

end w675311.w776185
