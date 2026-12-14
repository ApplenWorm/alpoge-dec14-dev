import P.M57288

namespace w823596.w384056

open Height NumberField AdmissibleAbsValues

section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit [Fintype ι] in
theorem w454035 (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

theorem w505307 [Algebra K M] (g : (K →+* ℂ) → ℝ) :
    ∏ φ : M →+* ℂ, g (φ.comp (algebraMap K M)) = (∏ ψ : K →+* ℂ, g ψ) ^ Module.finrank K M := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun φ : M →+* ℂ => φ.comp (algebraMap K M),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun φ hφ => congrArg g (Finset.mem_filter.mp hφ).2, Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K M ℂ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { φ.1 with commutes' := fun r => DFunLike.congr_fun φ.2 r }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext φ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem w469031 {x : ι → 𝓞 K} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : K)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : K)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', w454035, mul_assoc, mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

theorem w571830 [Algebra K M] (z : ι → K) :
    mulHeight (fun i => algebraMap K M (z i)) = mulHeight z ^ Module.finrank K M := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using mulHeight_zero
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) z
  choose x hx' using hb
  have w277002 : ((b : 𝓞 K) : K) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero b
  have ex : (fun i => (x i : K)) = ((b : 𝓞 K) : K) • z := funext fun i => hx' i
  have hx : x ≠ 0 := fun h => smul_ne_zero w277002 hz (by rw [← ex, h]; rfl)
  let y : ι → 𝓞 M := fun i => algebraMap (𝓞 K) (𝓞 M) (x i)
  have hy : y ≠ 0 := fun h => hx (funext fun i => FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
    ((congrFun h i).trans (map_zero _).symm))
  have w445233 : (fun i => (y i : M)) = algebraMap K M (b : 𝓞 K) • fun i => algebraMap K M (z i) :=
    funext fun i => (congrArg (algebraMap K M) (congrFun ex i)).trans (map_mul _ _ _)
  have h1 := w469031 hx
  have h2 := w469031 hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 K) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M, w445233,
    mulHeight_smul_eq_mulHeight _ (by simpa using w277002)] at h2
  rw [ex, mulHeight_smul_eq_mulHeight _ w277002] at h1
  have h3 := w505307 (M := M) fun ψ : K →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => hx (funext fun i => h _ ⟨i, rfl⟩)
  refine mul_right_cancel₀ (pow_ne_zero (Module.finrank K M) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

theorem w276655 (f : K →+* M) (z : ι → K) : logHeight (fun i => f (z i)) / Module.finrank ℚ M =
    logHeight z / Module.finrank ℚ K := by
  let _ : Algebra K M := f.toAlgebra
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h2 : (Module.finrank ℚ M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [div_eq_div_iff h2 h1, ← Module.finrank_mul_finrank ℚ K M, logHeight_eq_log_mulHeight,
    logHeight_eq_log_mulHeight, show (fun i => f (z i)) = fun i => algebraMap K M (z i) from rfl,
    w571830, Real.log_pow]
  push_cast
  ring

theorem w832783 (f : K →+* M) (z : K) :
    logHeight₁ (f z) / Module.finrank ℚ M = logHeight₁ z / Module.finrank ℚ K := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← w276655 f]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w033326 {x : ι → K} {y : κ → K} (hy : y ≠ 0) {N : ℝ} (hN : 1 ≤ N)
    (h₁ : ∀ (v : AbsoluteValue K ℝ) i, v (x i) ≤ N * ⨆ j, v (y j))
    (h₂ : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ i, v (x i) ≤ ⨆ j, v (y j)) :
    logHeight x ≤ Module.finrank ℚ K * Real.log N + logHeight y := by
  have w314287 : 0 < N := zero_lt_one.trans_le hN
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)) (logHeight_nonneg _)
  have : Nonempty ι := (Function.ne_iff.1 hx).nonempty
  rw [← Real.log_pow, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (by positivity) (mulHeight_ne_zero _), ← totalWeight_eq_finrank]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, ← mul_assoc]
  refine mul_le_mul ?_ (finprod_le_finprod₀ (by fun_prop (disch := assumption))
    (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
    fun v => ciSup_le (h₂ _ (isNonarchimedean _ v.2)))
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _))
  rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
    fun v _ => ciSup_le (h₁ v)

omit [NumberField K] in
theorem w318352 (v : AbsoluteValue K ℝ) {a : ι → K} {e : ι → ℕ} {n : ℕ} (he : ∀ t, e t < n) {z : K}
    (h : z ^ n + ∑ t, a t * z ^ e t = 0) {c N : ℝ} (hc : 1 ≤ c) (ha : ∀ t, v (a t) ≤ c) (hN : 1 ≤ N)
    (w573381 : ∀ (b : ι → K) (r : ℝ), 0 ≤ r → (∀ t, v (b t) ≤ r) → v (∑ t, b t) ≤ N * r) :
    v z ≤ N * c := by
  by_contra d
  have d1 : 1 ≤ v z := (one_le_mul_of_one_le_of_one_le hN hc).trans (not_le.1 d).le
  rcases n with _ | n
  · have : IsEmpty ι := ⟨fun t => (he t).not_ge (Nat.zero_le _)⟩
    simp at h
  have := w573381 (fun t => a t * z ^ e t) (c * v z ^ n) (by positivity) fun t => by
    rw [map_mul, map_pow]
    exact mul_le_mul (ha t) (pow_le_pow_right₀ d1 (Nat.lt_succ_iff.1 (he t))) (by positivity)
      (by positivity)
  rw [eq_neg_of_add_eq_zero_right h, v.map_neg, map_pow, pow_succ', ← mul_assoc] at this
  exact d (le_of_mul_le_mul_right this (by positivity))

theorem v950772 {T : κ × ι → Type} [∀ q, Fintype (T q)] (c : Option (Σ q, T q) → K)
    (c1 : c none = 1) (m : ∀ q, T q → κ → ℕ) (e : ∀ q, T q → ℕ) (n : κ × ι → ℕ)
    (he : ∀ q t, e q t < n q) {N : ℝ} (hN : 1 ≤ N) (hT : ∀ q, Fintype.card (T q) ≤ N) {x : ι → K}
    {y : κ → K} (hy : y ≠ 0) (h : ∀ j i, y j ≠ 0 → (x i / y j) ^ n (j, i) + ∑ t,
      c (some ⟨(j, i), t⟩) * (∏ l, (y l / y j) ^ m _ t l) * (x i / y j) ^ e _ t = 0) :
    logHeight x ≤ Module.finrank ℚ K * Real.log N + (logHeight c + logHeight y) := by
  have c0 : c ≠ 0 := fun d => one_ne_zero (c1.symm.trans (congrFun d none))
  have : Nonempty κ := (Function.ne_iff.1 hy).nonempty
  have key : ∀ (v : AbsoluteValue K ℝ) (N : ℝ), 1 ≤ N → (∀ q (b : T q → K) (r : ℝ), 0 ≤ r →
      (∀ t, v (b t) ≤ r) → v (∑ t, b t) ≤ N * r) → ∀ i,
      v (x i) ≤ N * ⨆ s : Option (Σ q, T q) × κ, v (c s.1 * y s.2) := fun v N hN w573381 i => by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => v (y j)
    obtain ⟨s, hs⟩ := Finite.exists_max fun s => v (c s)
    have w271445 : 0 < v (y j) := by
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      exact (v.pos hl).trans_le (hj l)
    have := w318352 v (he (j, i)) (h j i (v.pos_iff.1 w271445)) (c := v (c s))
      (by simpa [c1] using hs none) (fun t => by
        rw [map_mul, map_prod]
        refine (mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _)
          fun l _ => ?_)).trans (hs _)
        rw [map_pow, map_div₀]
        exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (hj l) w271445.le)) hN (w573381 _)
    rw [map_div₀, div_le_iff₀ w271445, mul_assoc, ← map_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (Finite.le_ciSup_of_le (f := fun s : Option (Σ q, T q) × κ => v (c s.1 * y s.2)) (s, j) le_rfl)
      (by linarith))
  rw [← logHeight_fun_mul_eq c0 hy]
  refine w033326 ?_ hN (fun v => key v N hN fun q b r w575353 hb => ?_) fun v w573381 i => by
    simpa using key v 1 le_rfl (fun q b r w575353 hb => w573381.apply_sum_univ_le.trans
      (by rw [one_mul]; exact Real.iSup_le hb w575353)) i
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
    exact Function.ne_iff.2 ⟨(none, l), by simpa [c1] using hl⟩
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun t _ => hb t).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hT q) w575353

end

end w823596.w384056
