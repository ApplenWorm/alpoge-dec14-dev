import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w966107
open MvPolynomial Filter Topology
variable {k ι : Type} [Field k] (e : k →+* ℂ)

theorem w455305 (y : ι → ℂ) (P : MvPolynomial ι k) : ∃ A : Polynomial ℂ, ∀ t, A.eval t = eval₂ e (t • y) P := by
  refine ⟨eval₂ (Polynomial.C.comp e) (fun i => Polynomial.X * Polynomial.C (y i)) P, fun t => (eval₂_comp_left (Polynomial.evalRingHom t) _ _ P).trans ?_⟩
  congr 1
  · ext; simp
  · funext i
    exact (Polynomial.eval_mul).trans (by rw [Polynomial.eval_X, Polynomial.eval_C]; rfl)
theorem hom [Fintype ι] {P : MvPolynomial ι k} {d : ℕ} (h : P.IsHomogeneous d) (t : ℂ) (y : ι → ℂ) : eval₂ e (t • y) P = t ^ d * eval₂ e y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support hm]
  ring
theorem ev (y : ι → k) (P : MvPolynomial ι k) : e (eval y P) = eval₂ e (e ∘ y) P := eval₂_comp_left e (RingHom.id k) y P
theorem all [Infinite k] (y : ι → k) (P : MvPolynomial ι k) (h : ∀ c : k, eval (c • y) P = 0) (t : ℂ) : eval₂ e (t • (e ∘ y)) P = 0 := by
  obtain ⟨A, hA⟩ := w455305 e (e ∘ y) P
  rw [← hA, A.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective e.injective).mono ?_), Polynomial.eval_zero]
  rintro _ ⟨c, rfl⟩
  have : e c • (e ∘ y) = e ∘ (c • y) := funext fun i => (map_mul e c (y i)).symm
  show A.eval _ = 0
  rw [hA, this, ← ev, h, map_zero]
theorem w237499 : ∃ π : ℂ →+ k, ∀ q, π (e q) = q ∧ ∀ w, π (w * e q) = π w * q := by
  let := e.toAlgebra
  obtain ⟨π, h⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  exact ⟨π.toAddMonoidHom, fun q => ⟨LinearMap.congr_fun h q, fun w => by rw [mul_comm, mul_comm _ q]; exact π.map_smul q w⟩⟩
theorem v122109 [Fintype ι] {P : MvPolynomial ι k} (h : P.IsHomogeneous 1) : ∃ c : ι → k, P = ∑ i, C (c i) * X i := by
  have : P ∈ Submodule.span k (Set.range (X : ι → MvPolynomial ι k)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]; exact h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 this
  exact ⟨c, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩

theorem w236842 {n : ℕ} (γ : Fin n → ℂ) (r : ℂ) (h : r ^ n + ∑ i, γ i * r ^ i.1 = 0) : ‖r‖ ≤ 1 + ∑ i, ‖γ i‖ := by
  have s : 0 ≤ ∑ i, ‖γ i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases k : ‖r‖ ≤ 1
  · linarith
  have k := not_le.1 k
  have p : 0 < ‖r‖ ^ n := by positivity
  refine le_trans (le_of_mul_le_mul_right ?_ p) (le_add_of_nonneg_left zero_le_one)
  calc ‖r‖ * ‖r‖ ^ n = ‖r‖ * ‖∑ i, γ i * r ^ i.1‖ := by rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
    _ ≤ ‖r‖ * ∑ i, ‖γ i * r ^ i.1‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg r)
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ k.le i.2) (norm_nonneg _)
theorem v485831 {n : ℕ} (γ : Fin n → ℂ) (A B : Polynomial ℂ) (h : ∀ t, A.eval t ^ n + ∑ i, γ i * A.eval t ^ i.1 * B.eval t ^ (n - i) = 0) :
    ∃ r, ‖r‖ ≤ 1 + ∑ i, ‖γ i‖ ∧ ∀ t, A.eval t = r * B.eval t := by
  let M : Polynomial ℂ := Polynomial.X ^ n + ∑ i, Polynomial.C (γ i) * Polynomial.X ^ i.1
  have M0 : M ≠ 0 := (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt γ)).ne_zero
  have hM : ∀ r, M.eval r = r ^ n + ∑ i, γ i * r ^ i.1 := fun r => by simp [M, Polynomial.eval_finsetSum]
  by_contra! z
  have f : ∀ r ∈ insert 0 {r | M.IsRoot r}, {t | (A - Polynomial.C r * B).IsRoot t}.Finite := fun r m => Polynomial.finite_setOf_isRoot fun q => by
    obtain ⟨t, ht⟩ := z r (m.elim (fun a => by rw [a, norm_zero]; positivity) fun a => w236842 γ r ((hM r).symm.trans a))
    exact ht (by rw [sub_eq_zero.1 q]; simp)
  refine Set.infinite_univ ((((Polynomial.finite_setOf_isRoot M0).insert 0).biUnion f).subset fun t _ => ?_)
  have a := h t
  by_cases b : B.eval t = 0
  · rw [Finset.sum_eq_zero fun i _ => by rw [b, zero_pow (by omega), mul_zero], add_zero] at a
    exact Set.mem_biUnion (.inl rfl) (by simpa using eq_zero_of_pow_eq_zero a)
  · refine Set.mem_biUnion (x := A.eval t / B.eval t) (.inr ((hM _).trans (mul_right_cancel₀ (pow_ne_zero n b) ?_))) (by simp [b])
    rw [zero_mul, ← a, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ b]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (B.eval t) i.2.le, mul_assoc, ← mul_assoc ((_ / _) ^ _), ← mul_pow, div_mul_cancel₀ _ b, mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem den {f : E → ℂ} (h : AnalyticOnNhd ℂ f Set.univ) (n : f ≠ 0) : Dense {z | f z ≠ 0} := fun z => by
  by_contra a
  have b : f =ᶠ[𝓝 z] 0 := (show ∀ᶠ y in 𝓝 z, y ∉ closure {z | f z ≠ 0} from isClosed_closure.isOpen_compl.mem_nhds a).mono fun y m => by_contra fun k => m (subset_closure k)
  have := NormedSpace.restrictScalars ℝ ℂ E
  exact n (funext fun y => h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial b trivial)
variable [Fintype ι]
theorem w464246 {Y : E → ι → ℂ} (h : AnalyticOnNhd ℂ Y Set.univ) (P : MvPolynomial ι k) : AnalyticOnNhd ℂ (fun z => eval₂ e (Y z) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q a b => simpa using a.fun_add b
  | mul_X p i a => simpa using a.mul (analyticOnNhd_pi_iff.1 h i)
theorem w403806 {Y : E → ι → ℂ} (h : AnalyticOnNhd ℂ Y Set.univ) (P P' : MvPolynomial ι k) (z : ∀ (t : ℂ) z, eval₂ e (t • Y z) (P * P') = 0) :
    (∀ (t : ℂ) z, eval₂ e (t • Y z) P = 0) ∨ ∀ (t : ℂ) z, eval₂ e (t • Y z) P' = 0 := by
  have a : AnalyticOnNhd ℂ (fun p : ℂ × E => p.1 • Y p.2) Set.univ := fun p _ => analyticAt_fst.smul ((h _ trivial).comp analyticAt_snd)
  refine or_iff_not_imp_left.2 fun n t w => ?_
  exact congrFun (Continuous.ext_on (den (w464246 e a P) fun q => n fun t w => congrFun q (t, w)) (w464246 e a P').continuous continuous_zero fun p m =>
    (mul_eq_zero.1 ((eval₂_mul e _).symm.trans (z p.1 p.2))).resolve_left m) (t, w)
theorem v233583 (w833144 : ∀ p q b : E → ℂ, Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b → (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q)
    {Y : E → ι → ℂ} (h : AnalyticOnNhd ℂ Y Set.univ) (P P' : MvPolynomial ι k) (n : ℕ) (c : Fin n → MvPolynomial ι k) (nz : ¬ ∀ (t : ℂ) z, eval₂ e (t • Y z) P' = 0)
    (hc : ∀ i, (c i).IsHomogeneous (n - i)) (z : ∀ (t : ℂ) z, eval₂ e (t • Y z) (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) = 0) :
    Dense {z | ∃ t : ℂ, t * eval₂ e (t • Y z) P' ≠ 0} ∧ ∃ r : E → ℂ, Differentiable ℂ r ∧ ∀ (t : ℂ) z, eval₂ e (t • Y z) P = r z * (t * eval₂ e (t • Y z) P') := by
  have a : ∀ (t : ℂ) (P : MvPolynomial ι k), AnalyticOnNhd ℂ (fun z => eval₂ e (t • Y z) P) Set.univ := fun t => w464246 e fun p _ => (h p trivial).const_smul (c := t)
  obtain ⟨t₀, h0⟩ : ∃ t : ℂ, (fun z => t * eval₂ e (t • Y z) P') ≠ 0 := by
    by_contra! q
    refine nz fun t w => ?_
    obtain ⟨A, hA⟩ := w455305 e (Y w) P'
    have : Polynomial.X * A = 0 := Polynomial.funext fun s => by simpa [hA] using congrFun (q s) w
    rw [← hA, (mul_eq_zero.1 this).resolve_left Polynomial.X_ne_zero, Polynomial.eval_zero]
  have a' : ∀ t : ℂ, AnalyticOnNhd ℂ (fun z => t * eval₂ e (t • Y z) P') Set.univ := fun t => (analyticOnNhd_const (v := t)).mul (a t P')
  have d := den (a' t₀) h0
  choose ρ h1 h2 using fun w => show ∃ r : ℂ, ‖r‖ ≤ 1 + ∑ i, ‖eval₂ e (Y w) (c i)‖ ∧ ∀ t : ℂ, eval₂ e (t • Y w) P = r * (t * eval₂ e (t • Y w) P') by
    obtain ⟨A, hA⟩ := w455305 e (Y w) P
    obtain ⟨B, hB⟩ := w455305 e (Y w) P'
    obtain ⟨r, w456038, w475049⟩ := v485831 (fun i => eval₂ e (Y w) (c i)) A (Polynomial.X * B) fun t => by
      rw [← z t w, eval₂_add, eval₂_sum, eval₂_pow, hA]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, hom e (hc i), Polynomial.eval_mul, Polynomial.eval_X, hB]
      ring
    exact ⟨r, w456038, fun t => by rw [← hA, w475049, Polynomial.eval_mul, Polynomial.eval_X, hB]⟩
  obtain ⟨r, r1, r2⟩ := w833144 _ _ (fun w => ((1 + ∑ i, ‖eval₂ e (Y w) (c i)‖ : ℝ) : ℂ)) (fun w => (a t₀ P w trivial).differentiableAt) (fun w => (a' t₀ w trivial).differentiableAt) h0
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_finsetSum _ fun i _ => (w464246 e h (c i)).continuous.norm))) fun w => by
      rw [h2, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((h1 w).trans (le_abs_self _)) (norm_nonneg _)
  refine ⟨d.mono fun w m => ⟨t₀, m⟩, r, r1, fun t => congrFun (Continuous.ext_on d (a t P).continuous (r1.continuous.mul (a' t).continuous) fun w m => ?_)⟩
  exact (h2 w t).trans (congrArg (· * _) (mul_right_cancel₀ m ((h2 w t₀).symm.trans (congrFun r2 w))))

end w249175.P.w966107
