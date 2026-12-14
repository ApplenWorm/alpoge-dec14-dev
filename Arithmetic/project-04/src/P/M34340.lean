import P.M55559

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w866033
open w772194 (v506607 w142498)

variable {n : ℕ}

private theorem w088022 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Differentiable ℂ fun z : v506607 n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact Differentiable.fun_sum fun k _ =>
    ((w247572 _).comp differentiable_fst).mul (differentiable_snd.pow k)

private theorem w622258 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (a : v506607 n) (s w : ℂ) :
    fderiv ℂ (fun z : v506607 n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2) (a, s) (0, w) =
      w * Q.derivative.eval₂ (MvPolynomial.eval a) s := by
  have h1 := (w088022 Q (a, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))
  have h2 := (Q.map (MvPolynomial.eval a)).hasDerivAt s
  simp only [Polynomial.derivative_map, Polynomial.eval_map] at h2
  rw [← h1.unique h2, ← smul_eq_mul, ← map_smul]
  simp

theorem w318603 {T : v506607 n → v506607 n} {ξ : v506607 n} (hT : DifferentiableAt ℂ T ξ)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
    (h₀ : ∀ j, ∀ᶠ ζ in 𝓝 ξ, (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j) = 0)
    (h₁ : ∀ j, (Q j).derivative.eval₂ (MvPolynomial.eval (T ξ)) (ξ j) ≠ 0) : (fderiv ℂ T ξ).det ≠ 0 := by
  intro w557112
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 w557112 (LinearMap.ker_eq_bot'.2 fun v w573381 => funext fun j => ?_)
  have hP : HasFDerivAt (fun ζ : v506607 n => (T ζ, ζ j))
      ((fderiv ℂ T ξ).prod (ContinuousLinearMap.proj j)) ξ := hT.hasFDerivAt.prodMk (hasFDerivAt_apply j ξ)
  have h0 : HasFDerivAt (fun ζ : v506607 n => (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j)) (0 : v506607 n →L[ℂ] ℂ) ξ :=
    (hasFDerivAt_const (0 : ℂ) ξ).congr_of_eventuallyEq (h₀ j)
  have h1 := HasFDerivAt.comp (f := fun ζ : v506607 n => (T ζ, ζ j)) ξ
    (w088022 (Q j) (T ξ, ξ j)).hasFDerivAt hP
  have h2 := h1.unique h0
  have h3 := DFunLike.congr_fun h2 v
  have hv' : fderiv ℂ T ξ v = 0 := w573381
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, hv',
    w622258, zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_right (h₁ j)

theorem w486278 {X : Type} [TopologicalSpace X] {U : w166840 X n} {f : Fin n → X → ℂ} {h : X → ℂ}
    (sh : w742713) (al : v864631) (hU : U.w712291) (hf : ∀ i, U.w418478 (f i)) (hh : U.w418478 h)
    (hi : U.Indep f h) : ∃ O σ, U.w166675 O σ ∧ ∃ ξ ∈ O, h (σ ξ) ≠ 0 ∧
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det ≠ 0 := by
  have H : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) ≠ 0 := fun j => by
    simpa using (al n X U h hU hh).2 f _ (fun _ => 1) hf hi (w113339 (MvPolynomial.X j)) (w268897 1)
      (hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩)
  choose Q hQ hQ' using H
  have hp : ∀ j, U.w418478 fun x => U.p x j := fun j => by simpa using w113339 (U := U) (MvPolynomial.X j)
  choose N G hG hG' using fun j => w425649 hf hh (hp j) (Q j).derivative
  obtain ⟨x₀, hx₀, h₀, -⟩ := hi 1 one_ne_zero
  obtain ⟨x, hx, w713276⟩ := w212932 sh hU (F := fun o : Option (Fin n) => o.elim h G)
    (fun o => by
      cases o with
      | none => exact hh.1
      | some j => exact (hG j).1)
    (fun o => by
      cases o with
      | none => exact ⟨x₀, hx₀, h₀⟩
      | some j =>
        obtain ⟨y, hy, hy0, hy'⟩ := hQ' j
        exact ⟨y, hy, (hG' j y hy hy0).trans_ne (mul_ne_zero (pow_ne_zero _ hy0) hy')⟩)
  obtain ⟨r, hr, σ, hσ, e⟩ := w334082 sh hU.1 hx
  have hb := ball_mem_nhds (U.p x) hr
  have hx0 : h (σ (U.p x)) ≠ 0 := e.symm ▸ w713276 none
  have hd := (hh.1 _ _ hσ).differentiableAt hb
  refine ⟨_, σ, hσ, U.p x, mem_ball_self hr, hx0, w318603
    (differentiableAt_pi.2 fun i => ?_) Q (fun j => ?_) fun j => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (((hf i).1 _ _ hσ).differentiableAt hb).mul (hd.inv hx0)
  · filter_upwards [hb, hd.continuousAt.eventually_ne hx0] with ζ hζ h0
    simpa only [(hσ.2.2 ζ hζ).2] using hQ j _ (hσ.2.2 ζ hζ).1 h0
  · rw [e]
    exact right_ne_zero_of_mul ((hG' j x hx (w713276 none)).symm.trans_ne (w713276 (some j)))

end w439130.w705092.v776857.w866033
