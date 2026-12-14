import P.M25578

namespace w242173.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}
namespace w421579

open Filter Topology Asymptotics Metric

omit [Fintype ι] in
theorem v565175 {Q : MvPolynomial ι ℂ} {l : ℕ} (h : Q.IsHomogeneous l) (c : ℂ) (v : ι → ℂ) :
    eval (c • v) Q = c ^ l * eval v Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support hd]
  ring

theorem v393700 {B : Type} [Fintype B] (G : B → E → ℂ) {a : E} (h : ∀ β, AnalyticAt ℂ (G β) a)
    (N : ℕ) : ∃ D : (Fin (Module.finrank ℂ E) → Fin N) → B → ℂ, ∀ c : B → ℂ,
      (∀ α, ∑ β, c β * D α β = 0) →
        (fun y => ∑ β, c β * G β (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ N := by
  classical
  let b := Module.finBasis ℂ E
  let τ : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → Fin (Module.finrank ℂ E) → Fin N :=
    fun x i => ⟨Fintype.card {k // x.2 k = i},
      ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)).trans_lt x.1.2⟩
  let L : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → B → ℂ :=
    fun x β => iteratedFDeriv ℂ x.1 (G β) a fun k => b (x.2 k)
  have key : ∀ x x', τ x = τ x' → L x = L x' := by
    rintro ⟨j, v⟩ ⟨j', v'⟩ e
    let σ : Fin j ≃ Fin j' := Equiv.ofFiberEquiv (f := v) (g := v') fun i =>
      Fintype.equivOfCardEq (congrArg Fin.val (congrFun e i))
    have hσ (k) : v' (σ k) = v k := Equiv.ofFiberEquiv_map (f := v) (g := v') _ k
    obtain rfl : j = j' := Fin.ext (Fin.equiv_iff_eq.1 ⟨σ⟩)
    funext β
    have := (h β).contDiffAt.iteratedFDeriv_comp_perm (fun k => b (v' k)) σ
    simp only [Function.comp_def, hσ] at this
    exact this
  refine ⟨fun α => if e : ∃ x, τ x = α then L e.choose else 0, fun c hc => ?_⟩
  have h1 (x) : ∑ β, c β * L x β = 0 := by
    have e : ∃ x', τ x' = τ x := ⟨x, rfl⟩
    have := hc (τ x)
    beta_reduce at this
    rwa [dif_pos e, key _ _ e.choose_spec] at this
  have h2 (j) (hj : j < N) (y : E) : ∑ β, c β * iteratedFDeriv ℂ j (G β) a (fun _ => y) = 0 := by
    have := Module.Basis.ext_multilinear (f := ∑ β, c β • (iteratedFDeriv ℂ j (G β) a).toMultilinearMap)
      (g := 0) (fun _ => b) fun v => by simpa using h1 ⟨⟨j, hj⟩, v⟩
    simpa using DFunLike.congr_fun this fun _ => y
  choose p hp using h
  refine (IsBigO.sum (s := Finset.univ) fun β _ =>
    ((hp β).isBigO_sub_partialSum_pow N).const_mul_left (c β)).congr_left fun y => ?_
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, FormalMultilinearSeries.partialSum, Finset.mul_sum,
    sub_eq_self]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero) ?_
  rw [mul_zero, ← h2 j (Finset.mem_range.1 hj) y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  obtain ⟨r, hr⟩ := hp β
  rw [← hr.factorial_smul y j, nsmul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
theorem w464246 (h : Cone U f) (Q : MvPolynomial ι ℂ) {u : E} (hu : u ∈ U) :
    AnalyticAt ℂ (fun x => eval (f x) Q) u :=
  AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (h.w464246 u hu) i) Q

theorem w018069 (h : Cone U f) : ∃ (A : Finset E) (L : ℕ), ↑A ⊆ U ∧ ∀ (l N : ℕ)
    (Q : MvPolynomial ι ℂ), Q.IsHomogeneous l → L * l ≤ N →
    (∀ a ∈ A, (fun y => eval (f (a + y)) Q) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1)) →
      ∀ u ∈ U, eval (f u) Q = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, w456038, w475049, w303567⟩ := h.w115587
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, 0, by simp, fun _ _ _ _ _ _ u hu => by simpa using w303567 u hu⟩
  obtain ⟨δ, δ0, hδ⟩ := w456038.exists_cthickening_subset_open h.isOpen w475049
  obtain ⟨A, a1, a2, a3⟩ := w456038.finite_cover_balls (half_pos δ0)
  obtain ⟨M, hM⟩ := (w456038.cthickening (r := δ)).exists_bound_of_continuousOn
    (h.w464246.continuousOn.mono hδ)
  obtain ⟨x₀, x1, w838305⟩ := w456038.exists_isMinOn ne (h.w464246.continuousOn.mono w475049).norm
  have m0 : 0 < ‖f x₀‖ := norm_pos_iff.2 (h.ne _ (w475049 x1))
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (M / ‖f x₀‖) (one_lt_two (α := ℝ))
  refine ⟨a2.toFinset, L, by simpa using a1.trans w475049, fun l N Q hQ hN H => ?_⟩
  have w032096 : ContinuousOn (fun x => eval (f x) Q) U := fun u hu =>
    (w464246 h Q hu).continuousAt.continuousWithinAt
  obtain ⟨z, w617143, w020316⟩ := w456038.exists_isMaxOn ne (w032096.mono w475049).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 w617143)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : (fun w => eval (f w) Q) =O[𝓝 a] fun w => ‖w - a‖ ^ (N + 1) := by
    have := (H a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have w586492 : eval (f a) Q = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun w => eval (f w) Q)
    (R₂ := 2 ^ N * ‖eval (f z) Q‖) (n := N)
    (fun w hw => (w464246 h Q (hδ (sub hw))).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      obtain ⟨k, hk, c, e⟩ := w303567 w (hδ (sub hw))
      have c1 : ‖c‖ ≤ 2 ^ L := by
        refine le_trans ?_ hL.le
        rw [le_div_iff₀ m0]
        refine (mul_le_mul_of_nonneg_left (w838305 hk) (norm_nonneg c)).trans ?_
        rw [← norm_smul, ← e]
        exact hM w (sub hw)
      beta_reduce
      rw [w586492, mem_closedBall_zero_iff, e, v565175 hQ, norm_mul, norm_pow]
      refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg c) c1 l).trans ?_) (w020316 hk) (norm_nonneg _)
        (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two hN)
    (by
      simp only [w586492, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow N.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [w586492, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  intro u hu
  obtain ⟨k, hk, c, e⟩ := w303567 u hu
  have : ‖eval (f k) Q‖ ≤ ‖eval (f z) Q‖ := w020316 hk
  rw [e, v565175 hQ, norm_le_zero_iff.1 (by linarith : ‖eval (f k) Q‖ ≤ 0), mul_zero]

end w421579

open w421579 in
theorem Cone.w499241 (h : Cone U f) {κ : Type} [Fintype κ]
    (hκ : Module.finrank ℂ E + 1 < Fintype.card κ) (y : κ → MvPolynomial ι ℂ) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (fun j => eval (c • f u) (y j)) P = 0 := by
  classical
  obtain ⟨A, L, hA, H⟩ := w018069 h
  obtain ⟨d, hd⟩ : ∃ d, ∑ j, (y j).totalDegree = d := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card * ((d + 1) * (L * d + 1) ^ Module.finrank ℂ E) = k := ⟨_, rfl⟩
  let m : (κ → Fin (k + 1)) → MvPolynomial ι ℂ := fun β => ∏ j, y j ^ (β j).1
  choose D hD using fun (a : A) (l : Fin (k * d + 1)) =>
    v393700 (fun β x => eval (f x) (homogeneousComponent l (m β))) (a := a)
      (fun β => w421579.w464246 h _ (hA a.2))
      (L * (k * d) + 1)
  let T : Matrix (A × Fin (k * d + 1) × (Fin (Module.finrank ℂ E) → Fin (L * (k * d) + 1)))
    (κ → Fin (k + 1)) ℂ := fun x β => D x.1 x.2.1 x.2.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((d + 1) * (k + 1) * ((L * d + 1) * (k + 1)) ^ Module.finrank ℂ E) := by
            gcongr <;> nlinarith [Nat.zero_le (L * d), Nat.zero_le k, Nat.zero_le d]
        _ = k * (k + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [mul_pow, pow_succ]
            linear_combination ((k + 1) ^ Module.finrank ℂ E * (k + 1)) * hk
        _ < (k + 1) ^ (Module.finrank ℂ E + 1 + 1) := by
            rw [pow_succ' _ (_ + 1)]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right k.succ_pos hκ))
  let e : (κ → Fin (k + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have w070244 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu t => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w070244.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (e β)) z
  have e1 : eval (fun j => eval (t • f u) (y j)) (∑ β, monomial (e β) (c β)) =
      eval (t • f u) (∑ β, c β • m β) := by
    simp [eval_monomial, Finsupp.prod_fintype, e, m, smul_eval]
  have dg : (∑ β, c β • m β).totalDegree ≤ k * d := by
    refine totalDegree_finsetSum_le fun β _ => (totalDegree_smul_le _ _).trans
      ((totalDegree_finsetProd _ _).trans ?_)
    rw [← hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (β j).2))
  rw [e1, ← sum_homogeneousComponent (∑ β, c β • m β), map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have l1 : l ≤ k * d := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans dg
  rw [w421579.v565175 (homogeneousComponent_isHomogeneous l _), H l (L * (k * d)) _
    (homogeneousComponent_isHomogeneous l _) (Nat.mul_le_mul_left _ l1) (fun a ha => ?_) u hu,
    mul_zero]
  refine (hD ⟨a, ha⟩ ⟨l, Nat.lt_succ_of_le l1⟩ c fun α => ?_).congr_left fun w => ?_
  · have := congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, ⟨l, Nat.lt_succ_of_le l1⟩, α)
    exact (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans this
  · simp [smul_eval]

end w242173.K
