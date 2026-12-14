import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w160693
open MvPolynomial Matrix
variable {A ι : Type}
theorem w481299 {Q : MvPolynomial ι ℂ} {n : ℕ} (h : Q.IsHomogeneous n) (c : ℂ) (x : ι → ℂ) : eval (c • x) Q = c ^ n * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  have e : ∑ i ∈ d.support, d i = n := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem v958648 (Q : MvPolynomial ι ℂ) (x : ι → ℂ) : ∃ B : Polynomial ℂ, (∀ c, B.eval c = eval (c • x) Q) ∧ ∀ n, B.coeff n = eval x (homogeneousComponent n Q) := by
  refine ⟨∑ n ∈ Finset.range (Q.totalDegree + 1), Polynomial.monomial n (eval x (homogeneousComponent n Q)), fun c => ?_, fun n => ?_⟩
  · conv_rhs => rw [← sum_homogeneousComponent Q, map_sum]
    refine (map_sum (Polynomial.evalRingHom c) _ _).trans (Finset.sum_congr rfl fun n _ => ?_)
    rw [w481299 (homogeneousComponent_isHomogeneous n Q), Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
  · refine (map_sum (Polynomial.lcoeff ℂ n) _ _).trans ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · rw [homogeneousComponent_eq_zero n Q (by omega), map_zero]
theorem v113605 {p : A → ι → ℂ} (h : ∀ H : Bool → MvPolynomial ι ℂ, (∀ t, (∃ n, (H t).IsHomogeneous n) ∧ ∃ a, eval (p a) (H t) ≠ 0) → ∃ a, ∀ t, eval (p a) (H t) ≠ 0)
    (Q Q' : MvPolynomial ι ℂ) (z : ∀ a (c : ℂ), eval (c • p a) (Q * Q') = 0) : (∀ a (c : ℂ), eval (c • p a) Q = 0) ∨ ∀ a (c : ℂ), eval (c • p a) Q' = 0 := by
  have k : ∀ R : MvPolynomial ι ℂ, (¬ ∀ a (c : ℂ), eval (c • p a) R = 0) → ∃ n a, eval (p a) (homogeneousComponent n R) ≠ 0 := fun R n => by
    by_contra m
    refine n fun a c => ?_
    obtain ⟨B, w747348, w583709⟩ := v958648 R (p a)
    rw [← w747348, show B = 0 from Polynomial.ext fun i => (w583709 i).trans (by_contra fun q => m ⟨i, a, q⟩), Polynomial.eval_zero]
  by_contra n
  obtain ⟨i, hi⟩ := k Q fun q => n (.inl q)
  obtain ⟨j, hj⟩ := k Q' fun q => n (.inr q)
  obtain ⟨a, ha⟩ := h (fun t => cond t (homogeneousComponent i Q) (homogeneousComponent j Q'))
    (Bool.forall_bool.2 ⟨⟨⟨j, homogeneousComponent_isHomogeneous j Q'⟩, hj⟩, ⟨i, homogeneousComponent_isHomogeneous i Q⟩, hi⟩)
  obtain ⟨B, w747348, w583709⟩ := v958648 Q (p a)
  obtain ⟨B', c1, c2⟩ := v958648 Q' (p a)
  rcases mul_eq_zero.1 (Polynomial.funext fun c => by rw [Polynomial.eval_mul, w747348, c1, ← map_mul, z, Polynomial.eval_zero] : B * B' = 0) with e | e
  · exact ha true ((w583709 i).symm.trans (by rw [e, Polynomial.coeff_zero]))
  · exact ha false ((c2 j).symm.trans (by rw [e, Polynomial.coeff_zero]))
variable [Fintype ι]
theorem w107538 {x : ℂ → ι → ℂ} {x' : ι → ℂ} {t : ℂ} (h : HasDerivAt x x' t) (Q : MvPolynomial ι ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ b, eval (x t) (pderiv b Q) * x' b) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p i a =>
    have e : ∑ b, eval (x t) (pderiv b (p * X i)) * x' b = (∑ b, eval (x t) (pderiv b p) * x' b) * x t i + eval (x t) p * x' i := by
      simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine congrArg₂ _ (Finset.sum_congr rfl fun b _ => by ring) ?_
      rw [Finset.sum_eq_single i (fun b _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero, zero_mul]) fun m => (m (Finset.mem_univ _)).elim,
        pderiv_X_self, map_one, mul_one]
    rw [e]
    simpa only [map_mul, eval_X] using a.fun_mul (hasDerivAt_pi.1 h i)
theorem w676138 {g : ℕ} {Y : (Fin g → ℂ) → ι → ℂ} (d : Differentiable ℂ Y) (ne : ∀ z, Y z ≠ 0) (w729444 : ∀ z t (c : ℂ), fderiv ℂ Y z t = c • Y z → t = 0) {p : A → ι → ℂ}
    (r1 : ∀ z, ∃ (a : A) (s : ℂ), s ≠ 0 ∧ p a = s • Y z) (r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ p a = s • Y z) : ∃ F : A → Matrix ι (Option (Fin g)) ℂ,
      (∀ n (Q : MvPolynomial ι ℂ), Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → ∀ a j, ∑ b, eval (p a) (pderiv b Q) * F a b j = 0) ∧ ∀ a v, F a *ᵥ v = 0 → v = 0 := by
  choose z s s0 e using r2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : A → (Option (Fin g) → ℂ) →ₗ[ℂ] ι → ℂ, ∀ a v, Φ a v = s a • (fderiv ℂ Y (z a) (v ∘ some) + v none • Y (z a)) :=
    ⟨fun a => s a • ((fderiv ℂ Y (z a)).toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ some + (LinearMap.proj none).smulRight (Y (z a))), fun _ _ => rfl⟩
  refine ⟨fun a => LinearMap.toMatrix' (Φ a), fun n Q hQ w684590 a j => ?_, fun a v h => ?_⟩
  · have k : ∀ v, ∑ b, eval (p a) (pderiv b Q) * Φ a v b = 0 := fun v => by
      have h0 : HasDerivAt (fun u : ℂ => z a + u • v ∘ some) (v ∘ some) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (v ∘ some)).const_add (z a)
      have h1 := (d (z a)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h0 (by simp)
      have h2 : HasDerivAt (fun u : ℂ => 1 + u * v none) (v none) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v none)).const_add 1
      have h3 := w107538 ((h2.fun_smul h1).fun_const_smul (s a)) Q
      have h4 : (fun u : ℂ => eval (s a • (1 + u * v none) • (Y ∘ fun u : ℂ => z a + u • v ∘ some) u) Q) = fun _ => 0 := _root_.funext fun u => by
        obtain ⟨a', t, t0, q⟩ := r1 (z a + u • v ∘ some)
        have w := w684590 a'
        rw [q, w481299 hQ] at w
        rw [w481299 hQ, w481299 hQ, Function.comp_apply, (mul_eq_zero.1 w).resolve_left (pow_ne_zero _ t0), mul_zero, mul_zero]
      rw [h4] at h3
      have h5 := h3.unique (hasDerivAt_const _ _)
      simp only [Function.comp_apply, zero_mul, zero_smul, add_zero, one_smul] at h5
      rw [e, hΦ]
      exact h5
    simp only [LinearMap.toMatrix'_apply]
    exact k _
  · rw [LinearMap.toMatrix'_mulVec, hΦ] at h
    have q := (smul_eq_zero.1 h).resolve_left (s0 a)
    have t := w729444 (z a) (v ∘ some) (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left q)
    rw [t, map_zero, zero_add] at q
    exact _root_.funext (Option.forall.2 ⟨(smul_eq_zero.1 q).resolve_right (ne _), congrFun t⟩)
theorem v957874 {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] κ → ℂ) (k : κ) : ∃ R : MvPolynomial ι ℂ, R.IsHomogeneous 1 ∧ ∀ x, L x k = eval x R := by
  classical
  refine ⟨∑ b, C (LinearMap.toMatrix' L k b) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ b, fun x => ?_⟩
  rw [← LinearMap.toMatrix'_mulVec]
  simp only [map_sum, map_mul, eval_C, eval_X]
  rfl
theorem w361913 (g : ℕ) : ¬ Fintype.card (Option (Fin g) → Fin (((g + 1) * 4 ^ 2) ^ g + 1)) ≤ ((g + 1) * ((g + 1) * 4 ^ 2) ^ g * 4 ^ 2) ^ Fintype.card (Fin g) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm, mul_pow _ (_ ^ g), ← pow_succ']
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero).not_ge
theorem w566004 {K T : Type} [Field K] (e : K →+* ℂ) (ρ : ι → ℂ) (u : T → ι → K) (w : ι → K) (H : ∀ p : ι → K, (∀ t, p ⬝ᵥ u t = 0) → p ⬝ᵥ w = 0)
    (h : ∀ t, ∑ m, ρ m * e (u t m) = 0) : ∑ m, ρ m * e (w m) = 0 := by
  let _ := e.toAlgebra
  have k : ∀ (l : Module.Dual K ℂ) (y : ι → K), l (∑ m, ρ m * e (y m)) = (fun m => l (ρ m)) ⬝ᵥ y := fun l y => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => (congrArg l (mul_comm _ _)).trans ((l.map_smul (y m) (ρ m)).trans (mul_comm _ _))
  exact (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => (k l w).trans (H _ fun t => (k l _).symm.trans (by rw [h, map_zero]))
theorem w401430 {K : Type} [Field K] (e : K →+* ℂ) {d : ℕ} (ρ : (Fin d → ι) → ℂ) (y : ι → K) :
    eval (e ∘ y) (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial ι ℂ) = ∑ m, ρ m * e (∏ j, y (m j)) := by
  simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Function.comp_apply]
end w249175.P.w160693
