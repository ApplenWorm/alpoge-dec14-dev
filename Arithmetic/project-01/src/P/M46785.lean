import Mathlib

namespace w277889

open MvPolynomial Module Filter Topology

variable {ι τ E : Type} [Fintype ι] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {φ : E → ι → ℂ} {e : E} (w : (ι → ℂ) →ₗ[ℂ] (τ → ℂ))

omit [Fintype τ] in
private theorem w080072 {a : ℂ → τ → ℂ} (ha : HasDerivAt a 0 0) (q : MvPolynomial τ ℂ) :
    HasDerivAt (fun t => eval (a t) q) 0 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p n hp => simpa using hp.fun_mul (hasDerivAt_pi.1 ha n)

omit [Fintype τ] in
private theorem w199273 {a : ℂ → τ → ℂ} (ha : HasDerivAt a 0 0) {b : ℂ → ℂ} {d : ℂ}
    (hb : HasDerivAt b d 0) (P : Polynomial (MvPolynomial τ ℂ)) :
    HasDerivAt (fun t => P.eval₂ (eval (a t)) (b t)) (P.derivative.eval₂ (eval (a 0)) (b 0) * d) 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval₂_add, add_mul] using hp.fun_add hq
  | monomial n q =>
    have h := (w080072 ha q).fun_mul (hb.fun_pow n)
    simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, map_mul, map_natCast]
    convert h using 1
    ring

private theorem w310208 {σ : Type} {G : MvPolynomial σ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (c : ℂ) (p : σ → ℂ) : eval (c • p) G = c ^ n * eval p G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring

private theorem w458412 {σ : Type} {F : MvPolynomial σ ℂ} {p : σ → ℂ}
    (h : ∀ c : ℂ, c ≠ 0 → eval (c • p) F = 0) (r : ℕ) : eval p (homogeneousComponent r F) = 0 := by
  rcases lt_or_ge F.totalDegree r with hr | hr
  · rw [homogeneousComponent_eq_zero _ _ hr, map_zero]
  let A : Polynomial ℂ :=
    ∑ i ∈ Finset.range (F.totalDegree + 1), Polynomial.monomial i (eval p (homogeneousComponent i F))
  have hA : A = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot A ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c hc => ?_)
    have h1 := h c hc
    rw [← sum_homogeneousComponent F, map_sum] at h1
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, A, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by
      rw [w310208 (homogeneousComponent_isHomogeneous i F), mul_comm]
  have h2 := congrArg (fun B => Polynomial.coeff B r) hA
  simpa [A, Polynomial.coeff_monomial, Nat.lt_succ_iff, hr] using h2

theorem w742584 (hτ : Fintype.card τ = finrank ℂ E) (hφ : AnalyticAt ℂ φ e)
    (inj : ∀ v, w (fderiv ℂ φ e v) = 0 → v = 0) : ∃ s : (τ → ℂ) → E, DifferentiableAt ℂ s (w (φ e)) ∧
      s (w (φ e)) = e ∧ ∀ᶠ u in 𝓝 (w (φ e)), w (φ (s u)) = u := by
  have := FiniteDimensional.complete ℂ E
  let A : E →ₗ[ℂ] τ → ℂ := w ∘ₗ (fderiv ℂ φ e : E →ₗ[ℂ] ι → ℂ)
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 inj
  let B : E ≃L[ℂ] τ → ℂ :=
    (A.linearEquivOfInjective hA (by rw [← hτ, finrank_fintype_fun_eq_card])).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (fun x => w (φ x)) (B : E →L[ℂ] τ → ℂ) e := by
    have h := (LinearMap.toContinuousLinearMap w).hasStrictFDerivAt.comp e hφ.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨hs.localInverse _ _ _, hs.to_localInverse.hasFDerivAt.differentiableAt, hs.localInverse_apply_image,
    hs.eventually_right_inverse⟩

omit [FiniteDimensional ℂ E] in
theorem w578704 (hφ : AnalyticAt ℂ φ e) {P : Polynomial (MvPolynomial τ ℂ)} {i : ι}
    (root : ∀ᶠ x in 𝓝 e, P.eval₂ (eval (w (φ x))) (φ x i) = 0)
    (simple : P.derivative.eval₂ (eval (w (φ e))) (φ e i) ≠ 0) {v : E} (w573381 : w (fderiv ℂ φ e v) = 0) :
    fderiv ℂ φ e v i = 0 := by
  have hl : HasDerivAt (fun t : ℂ => e + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add e
  have hg : HasDerivAt (fun t : ℂ => φ (e + t • v)) (fderiv ℂ φ e v) 0 :=
    hφ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have ha : HasDerivAt (fun t : ℂ => w (φ (e + t • v))) 0 0 := by
    have h := (LinearMap.toContinuousLinearMap w).hasFDerivAt.comp_hasDerivAt 0 hg
    rwa [LinearMap.coe_toContinuousLinearMap', w573381] at h
  have h1 := w199273 ha (hasDerivAt_pi.1 hg i) P
  have ht : Tendsto (fun t : ℂ => e + t • v) (𝓝 0) (𝓝 e) := by simpa using hl.continuousAt.tendsto
  have h2 := (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (ht.eventually root)
  have h3 := h1.unique h2
  simp only [zero_smul, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left simple

omit [Fintype τ] in
theorem w648709 {κ : Type} [Fintype κ] {T : Set (Option κ → ℂ)}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T) (u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) {Q : Polynomial (MvPolynomial τ ℂ)}
    (hQ : Q.Monic) {r : ℕ} (hr : Q.natDegree ≤ r) (h : ∀ p ∈ T, Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  let L : τ → MvPolynomial κ ℂ := fun t => ∑ k, C (u (Pi.single k 1) t) * X k
  have hL : ∀ (s : κ → ℂ) (t : τ), eval s (L t) = u s t := fun s t => by
    conv_rhs => rw [pi_eq_sum_univ' s, map_sum]
    simp [L, Finset.sum_apply, mul_comm]
  let ψ : MvPolynomial τ ℂ →+* MvPolynomial κ ℂ := eval₂Hom C L
  have hψ : ∀ s : κ → ℂ, (eval s).comp ψ = eval (u s) := fun s => by
    ext <;> simp [ψ, hL]
  let Q' := Polynomial.X ^ (r - Q.natDegree) * Q
  have hQ' : Q'.coeff r = 1 := by
    have : r = Q.natDegree + (r - Q.natDegree) := by omega
    conv_lhs => rw [this]
    rw [Polynomial.coeff_X_pow_mul, hQ.coeff_natDegree]
  let F := (optionEquivLeft ℂ κ).symm (Q'.map ψ)
  have hF : ∀ p ∈ T, eval p F = 0 := fun p hp => by
    have hp' : p = fun x => Option.elim x (p none) (p ∘ some) := funext fun x => by cases x <;> rfl
    rw [hp', optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, Polynomial.map_map, hψ, Polynomial.eval_map,
      Polynomial.eval₂_mul, h p hp, mul_zero]
  refine ⟨homogeneousComponent r F, homogeneousComponent_isHomogeneous r F, ?_, fun p hp =>
    w458412 (fun c hc => hF _ (cone p hp c hc)) r⟩
  rw [coeff_homogeneousComponent, Finsupp.degree_single, ite_eq_left rfl, ← Finsupp.optionElim_zero,
    ← optionEquivLeft_coeff_coeff, AlgEquiv.apply_symm_apply, Polynomial.coeff_map, hQ', map_one]
  simp

end w277889
