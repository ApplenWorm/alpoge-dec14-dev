import Mathlib

set_option autoImplicit false
namespace w399838.w561525.w337339
open Filter Topology MvPolynomial
variable {κ : Type} [Fintype κ]

theorem w263977 {n : ℕ} {l : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ} {O : ValuationSubring ℂ} {π a : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (v : ∀ i, O.valuation (l i) = O.valuation π) (w464246 : AnalyticAt ℂ f 0) (e : ∀ᶠ y in 𝓝 0, f (l * y) = a * f y) (k : ℕ)
    (h : O.valuation a = O.valuation π ^ k) : ∀ᶠ y in 𝓝 0, f y = (k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0 fun _ => y := by
  have q : O.valuation π ≠ 0 := O.valuation.ne_zero_iff.2 p0
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := .piCongrRight fun i =>
    .unitsEquivAut ℂ (.mk0 (l i) (O.valuation.ne_zero_iff.1 ((v i).trans_ne q)))
  have hL : ∀ y, L y = l * y := fun y => funext fun i => mul_comm _ _
  have z : ∀ m ≠ k, iteratedFDeriv ℂ m f 0 = 0 := fun m ne => by
    have h1 := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (x := 0) trivial m
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero,
      ((show f ∘ L =ᶠ[𝓝 0] a • f from e.mono fun y u => (congrArg f (hL y)).trans u).iteratedFDeriv ℂ m).eq_of_nhds,
      iteratedFDeriv_const_smul_apply w464246.contDiffAt] at h1
    refine ContinuousMultilinearMap.toMultilinearMap_injective (Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ _) fun I => ?_)
    have := (DFunLike.congr_fun h1 fun j => Pi.basisFun ℂ _ (I j)).trans ((congrArg (iteratedFDeriv ℂ m f 0) (funext fun j =>
      (hL _).trans (funext fun i => by by_cases c : i = I j <;> simp [c]))).trans
        ((iteratedFDeriv ℂ m f 0).map_smul_univ (fun j => l (I j)) fun j => Pi.basisFun ℂ _ (I j)))
    refine (mul_eq_mul_right_iff.1 this).resolve_left fun u => ne (pow_right_injective₀ (zero_lt_iff.2 q) p1.ne ?_)
    simp [← h, u, v]
  obtain ⟨p, r, hp⟩ := w464246
  filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with y m
  exact (zero_add y ▸ hp.hasSum_iteratedFDeriv m).unique (hasSum_single k fun j ne => by simp [z j ne])
theorem w022064 {x C : ℝ} {k : ℕ} (p : 0 < k) (h : x ^ k ≤ C) : x ≤ max 1 C :=
  (le_total x 1).elim le_max_of_le_left fun u => le_max_of_le_right ((le_self_pow₀ u p.ne').trans h)
theorem w744003 {P : Polynomial (MvPolynomial κ ℂ)} (m : P.Monic) (c : ℝ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ c → ∀ z, (P.map (eval x)).eval z = 0 → ‖z‖ ≤ C := by
  choose C hC using fun i => (isCompact_closedBall (0 : κ → ℂ) c).exists_bound_of_continuousOn (continuous_eval (P.coeff i)).continuousOn
  refine ⟨((Finset.range P.natDegree).sup (fun i => (C i).toNNReal) + 1 : NNReal), fun x b z r => NNReal.coe_le_coe.2
    ((Polynomial.IsRoot.norm_lt_cauchyBound (m.map _).ne_zero r).le.trans ?_)⟩
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map]
  refine add_le_add_left (Finset.sup_mono_fun fun i _ => NNReal.coe_le_coe.1 (le_trans ?_ (C i).le_coe_toNNReal)) _
  rw [Polynomial.coeff_map]
  exact hC i x (mem_closedBall_zero_iff.2 b)
theorem hom {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ m => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h (mem_support_iff.1 m), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one, mul_left_comm]
  rfl
theorem hb {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) : ∃ C : ℝ, ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun x => by
    rw [eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [show j = ∑ i, μ i by rw [← h (mem_support_iff.1 m), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl,
      ← Finset.prod_pow_eq_pow_sum, norm_prod]
    simp only [norm_pow]
    gcongr with i
    exact norm_le_pi_norm x i⟩
theorem v642264 {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous 1) (x : κ → ℂ) : eval x P = ∑ i, P.coeff (.single i 1) * x i := by
  rw [← congrArg (eval x) (h.sum_X_mul_pderiv.trans (one_smul _ _)), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (h.pderiv (i := i)).totalDegree_le), coeff_pderiv]
  simp [mul_comm]
omit [Fintype κ] in
theorem w972899 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} {a b : κ → E → ℂ} (w015032 : ∀ i, DifferentiableOn ℂ (a i) Ω)
    (w271599 : ∀ i, DifferentiableOn ℂ (b i) Ω) (n : ∀ p ∈ Ω, ∃ i, b i p ≠ 0) (e : ∀ p ∈ Ω, ∀ i j, a i p * b j p = a j p * b i p) :
    ∃ φ, DifferentiableOn ℂ φ Ω ∧ ∀ p ∈ Ω, ∀ i, a i p = φ p * b i p := by
  have : ∀ p ∈ Ω, ∃ t, ∀ i, a i p = t * b i p := fun p m =>
    let ⟨j, u⟩ := n p m
    ⟨a j p / b j p, fun i => by rw [div_mul_eq_mul_div, eq_div_iff u, e p m]⟩
  choose! φ h using this
  refine ⟨φ, fun p m => ?_, h⟩
  obtain ⟨j, u⟩ := n p m
  refine ((w015032 j p m).mul ((w271599 j p m).inv u)).congr_of_eventuallyEq_of_mem ?_ m
  filter_upwards [(w271599 j p m).continuousWithinAt.eventually_ne u, self_mem_nhdsWithin] with x v w
  exact (eq_mul_inv_iff_mul_eq₀ v).2 (h x w j).symm
theorem w440554 {S : (κ → ℂ) → Prop} {x : κ → ℂ} :
    (∀ᶠ y in 𝓝[≠] x, ¬ S y) ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - x i‖ ≤ ε) → y = x := by
  rw [eventually_nhdsWithin_iff, Metric.nhds_basis_closedBall.eventually_iff]
  refine exists_congr fun ε => and_congr_right fun p => forall_congr' fun y => ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff p.le]
  simp only [dist_eq_norm, Set.mem_compl_singleton_iff]
  tauto
theorem w361913 (S : (κ → ℂ) → Prop) : {x | S x ∧ ∀ᶠ y in 𝓝[≠] x, ¬ S y}.Countable :=
  have := (discreteTopology_subtype_iff (S := {x | S x ∧ ∀ᶠ y in 𝓝[≠] x, ¬ S y})).2 fun _ m =>
    inf_principal_eq_bot.2 (m.2.mono fun _ u v => u v.1)
  countable_of_Lindelof_of_discrete

end w399838.w561525.w337339
