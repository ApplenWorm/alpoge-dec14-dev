import P.M45247

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open MvPolynomial

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem w455868 : w046919 := by
  rintro ρ μ _ A B hB hA ⟨x, x0, hx⟩
  classical
  let r : ρ → μ → ℚ := fun i k => A i k
  let φ : (μ → ℚ) → (μ → ℚ) →ₗ[ℚ] ℚ := fun z => Fintype.linearCombination ℚ z
  have hφ : ∀ z i, φ z (r i) = ∑ k, (A i k : ℚ) * z k := fun z i => by simp [φ, r, Fintype.linearCombination_apply]
  obtain ⟨κ, a, -, sp, li⟩ := exists_linearIndependent' ℚ r
  have := li.finite
  have := Fintype.ofFinite κ
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 x0
  have lt : Fintype.card κ < Fintype.card μ := by
    rw [← finrank_span_eq_card li, ← Module.finrank_fintype_fun_eq_card ℚ (η := μ)]
    refine Submodule.finrank_lt fun e => hk₀ ?_
    have : Submodule.span ℚ (Set.range (r ∘ a)) ≤ LinearMap.ker (φ x) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hφ x _).trans (hx _))
    simpa [φ] using this (e ▸ Submodule.mem_top : Pi.single k₀ 1 ∈ _)
  have all : ∀ z : μ → ℤ, (∀ i, ∑ k, A (a i) k * z k = 0) → ∀ i, ∑ k, A i k * z k = 0 := fun z hz i => by
    have : Submodule.span ℚ (Set.range (r ∘ a)) ≤ LinearMap.ker (φ fun k => z k) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hφ _ _).trans (by exact_mod_cast hz i))
    have h := (hφ _ i).symm.trans (this (sp ▸ Submodule.subset_span ⟨i, rfl⟩))
    exact_mod_cast h
  have h1 : 1 ≤ Fintype.card μ * B := Nat.mul_pos (by omega) hB
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with e | l
  · have := Fintype.card_eq_zero_iff.1 e
    exact ⟨1, fun e => one_ne_zero (congrFun e k₀), all _ fun i => isEmptyElim i, fun k => by
      rw [Pi.one_apply, abs_one]; exact_mod_cast Nat.one_le_pow _ _ h1⟩
  obtain ⟨z, z0, hz, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of fun i k => A (a i) k) lt l
  refine ⟨z, z0, all z fun i => congrFun hz i, fun k => ?_⟩
  have w747348 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have n1 : ‖(Matrix.of fun i k => A (a i) k)‖ ≤ B := (Matrix.norm_le_iff (by positivity)).2 fun i k => by
    rw [Matrix.of_apply, Int.norm_eq_abs]; exact_mod_cast hA (a i) k
  have l' : (Fintype.card κ : ℝ) + 1 ≤ Fintype.card μ := by exact_mod_cast lt
  have c0 : (0 : ℝ) ≤ Fintype.card κ := by positivity
  have := (norm_le_pi_norm z k).trans (hb.trans ((Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (max_le w747348 n1) (by positivity)) (div_nonneg c0 (by linarith))).trans
    (Real.rpow_le_rpow_of_exponent_le (z := Fintype.card μ) (by exact_mod_cast h1)
      ((div_le_self c0 (by linarith)).trans (by linarith)))))
  rw [Real.rpow_natCast, Int.norm_eq_abs] at this
  exact_mod_cast this

theorem w270506 {σ L R : Type} [Fintype σ] [CommRing R] [CommRing L] [Algebra R L] (y : σ → L) (s : σ →₀ ℕ) (a : R) :
    aeval y (monomial s a) = algebraMap R L a * ∏ i, y i ^ s i := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

theorem v911530 {σ L : Type} [Fintype σ] [Field L] [CharZero L] (G : MvPolynomial σ ℚ) (n : ℕ)
    (h : ∀ i, G.degreeOf i ≤ n) : ∃ G' : MvPolynomial σ ℚ, (∀ i, G'.degreeOf i ≤ n) ∧ ∀ y : σ → L, (∀ i, y i ≠ 0) →
      aeval y G * (∏ i, (y i)⁻¹) ^ n = aeval (fun i => (y i)⁻¹) G' := by
  refine ⟨∑ s ∈ G.support, monomial (Finsupp.equivFunOnFinite.symm fun i => n - s i) (G.coeff s), fun i =>
    (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => ?_), fun y hy => ?_⟩
  · rw [degreeOf_monomial_eq _ _ (mem_support_iff.1 hs)]; simp
  · conv_lhs => rw [G.as_sum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [w270506, w270506, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((monomial_le_degreeOf i hs).trans (h i))
    change _ = (y i)⁻¹ ^ (n - s i)
    rw [hk, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hy i), one_pow, one_mul]

theorem w443454 : w929370 := by
  intro σ L _ _ _ y hy
  have w253539 := hy.ne_zero
  have p0 : ∏ i, (y i)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (w253539 i)
  have inj := algebraicIndependent_iff.1 hy
  refine ⟨algebraicIndependent_iff.2 fun G hG => ?_, fun G D => ⟨fun h => (v911530 G D h).imp fun G' h => h.2 y w253539, ?_⟩⟩
  · obtain ⟨G', -, h⟩ := v911530 (L := L) G _ (degreeOf_le_totalDegree G)
    have h1 := h _ fun i => inv_ne_zero (w253539 i)
    simp only [hG, zero_mul, inv_inv] at h1
    have h2 := h y w253539
    rw [inj G' h1.symm, map_zero] at h2
    exact inj G ((mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ p0))
  · rintro ⟨G', hG'⟩ i
    obtain ⟨G'', d, h⟩ := v911530 (L := L) G' _ (degreeOf_le_totalDegree G')
    have h1 := h _ fun i => inv_ne_zero (w253539 i)
    simp only [inv_inv] at h1
    let M : ℕ → MvPolynomial σ ℚ := fun n => monomial (Finsupp.equivFunOnFinite.symm fun _ => n) 1
    have m1 : ∀ n, aeval y (M n) = (∏ i, y i) ^ n := fun n => by
      rw [w270506, map_one, one_mul, ← Finset.prod_pow]; rfl
    have w066881 : ∀ n, (M n).degreeOf i = n := fun n => degreeOf_monomial_eq _ _ one_ne_zero
    have e : G * M G'.totalDegree = M D * G'' := sub_eq_zero.1 (inj _ (by
      have : (∏ i, y i) ^ D * (∏ i, (y i)⁻¹) ^ D = 1 := by
        rw [← mul_pow, Finset.prod_inv_distrib, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => w253539 i), one_pow]
      rw [map_sub, map_mul, map_mul, m1, m1]
      change _ - _ * aeval (fun i => y i) G'' = 0
      rw [← h1, ← hG']
      linear_combination (-aeval y G * (∏ i, y i) ^ G'.totalDegree) * this))
    by_cases h0 : G = 0
    · simp [h0]
    have h2 := degreeOf_mul_le i (M D) G''
    rw [← e, degreeOf_mul_eq h0 (by simp [M]), w066881, w066881] at h2
    have := d i
    omega

theorem w463775 (p : Polynomial ℂ) {B : ℝ} (h : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ B) (k : ℕ) :
    ‖p.coeff k‖ ≤ B := by
  have e : iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']; exact funext fun x => Polynomial.deriv _
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := B)
    (f := fun x => p.eval x) k one_pos p.differentiable.diffContOnCl fun x hx => h x (by simpa using hx)
  rw [e] at this
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast, one_pow, div_one] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast k.factorial_pos)

theorem w049549 {ι R : Type} [CommRing R] (s : Finset ι) (q : ι → Polynomial R) (n : ι → ℕ)
    (h : ∀ i, (q i).natDegree ≤ n i) : (∏ i ∈ s, q i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, q i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (q i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add (h i) ih.1), by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h i) ih.1, ih.2]⟩

theorem w771658 (p1 : w047994) : w113473 := by
  intro σ _ P hP
  classical
  set d := P.totalDegree with hd
  have dg : ∀ s : σ →₀ ℕ, (s.sum fun _ e => e) = ∑ i, s i := fun s => Finsupp.sum_fintype _ _ fun _ => rfl
  let H : MvPolynomial σ ℤ := ∑ s ∈ P.support with ∑ i, s i = d, monomial s (P.coeff s)
  have H0 : H ≠ 0 := by
    obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun s => s.sum fun _ e => e
    intro h
    have := congrArg (fun p : MvPolynomial σ ℤ => p.coeff s) h
    simp only [H, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter] at this
    rw [if_pos ⟨hs, (dg s).symm.trans e.symm⟩] at this
    exact mem_support_iff.1 hs (by simpa using this)
  have := mt (eq_zero_of_eval_zero_at_prod_finset H (fun _ => Finset.Icc 1 ((d : ℤ) + 1)) fun i => by
    refine lt_of_le_of_lt ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => ?_)) (show d < _ by simp)
    rw [Finset.mem_filter] at hs
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.1 hs.1), ← hs.2]
    exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) H0
  simp only [not_forall, Finset.mem_Icc] at this
  obtain ⟨x, hx, hN⟩ := this
  obtain ⟨c, rfl⟩ : ∃ c : σ → ℕ, x = fun i => (c i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (by linarith [(hx i).1])).symm⟩
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ d + 1 := fun i => by have := hx i; beta_reduce at this; omega
  refine ⟨c, _, hN, hc, ?_⟩
  intro Q
  let l : σ → Polynomial (MvPolynomial σ ℤ) := fun i =>
    Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X
  have l1 : ∀ i, (l i).natDegree ≤ 1 := fun i => by simp only [l]; compute_degree
  have w079641 : ∀ i, (l i).coeff 1 = C (c i : ℤ) := fun i => by
    simp only [l, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    rw [Polynomial.coeff_C_ne_zero one_ne_zero, zero_add]
  have m := fun s : σ →₀ ℕ => w049549 Finset.univ (fun i => l i ^ s i) (fun i => s i * 1) fun i =>
    Polynomial.natDegree_pow_le_of_le _ (l1 i)
  simp only [Polynomial.coeff_pow_of_natDegree_le (l1 _), w079641] at m
  simp only [mul_one] at m
  have w137746 : Q = ∑ s ∈ P.support, Polynomial.C (C (P.coeff s)) * ∏ i, l i ^ s i := by
    change aeval l P = _
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [w270506]; simp
  have sd : ∀ s ∈ P.support, ∑ i, s i ≤ d := fun s hs => dg s ▸ le_totalDegree hs
  have c1 : Q.coeff d = C (eval (fun i => (c i : ℤ)) H) := by
    rw [w137746, Polynomial.finsetSum_coeff, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Polynomial.coeff_C_mul]
    split_ifs with e
    · rw [← e, (m s).2, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
      simp only [map_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((m s).1.trans_lt (lt_of_le_of_ne (sd s hs) e)), mul_zero]
  refine ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [c1]; exact C_ne_zero.2 hN), c1,
    fun D B h k t ρ h1 h2 => ?_⟩
  · rw [w137746]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (Polynomial.natDegree_C_mul_le _ _).trans ((m s).1.trans (sd s hs))
  · have w577489 : (d : ℝ) ≤ D := by exact_mod_cast (p1 σ P D B h).1
    rw [← w576856, ← Polynomial.coeff_map]
    refine w463775 _ (fun             V hV => ?_) k
    have e : (Q.map (w059768 t)).eval V = aeval (fun i => t i + c i * V) P := by
      rw [Polynomial.eval_map]
      refine (map_aeval l (Polynomial.eval₂RingHom (w059768 t) V) P).trans ?_
      rw [aeval_def, coe_eval₂Hom]
      congr 1
      · exact RingHom.ext_int _ _
      · funext i; simp [l]
    have w109557 : (0 : ℝ) ≤ D := by positivity
    rw [e, mul_comm _ B, mul_assoc,   ← mul_pow]
    refine h _ _ (by nlinarith) fun   i => (norm_add_le _ _).trans ?_
    have : (c i : ℝ) ≤ d + 1 := by    exact_mod_cast (hc i).2
    rw [norm_mul, hV, mul_one, Complex.norm_natCast]
    nlinarith [h2 i]

end w810138.w250134
