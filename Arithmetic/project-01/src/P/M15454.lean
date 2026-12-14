module
public import P.M71067

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

lemma w103100 {K : Type} [Field K] [NumberField K] {z : K}
    (hz : IsIntegral ℤ z) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ Real.exp B) :
    logHeight₁ z ≤ finrank ℚ K * B := by
  have hR : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  have h2 : ∀ w : FinitePlace K, max (w z) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K w.maximalIdeal ⟨z, hz⟩
  have w573381 : ∀ v : InfinitePlace K, v z ≤ Real.exp B := fun v => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact h _
  have hm : mulHeight₁ z ≤ Real.exp B ^ finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, Real.exp B ^ v.mult := by
          gcongr with v _
          exact max_le (w573381 v) hR
      _ = Real.exp B ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ z = Real.log (mulHeight₁ z) := rfl
    _ ≤ Real.log (Real.exp B ^ finrank ℚ K) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ z)) hm
    _ = finrank ℚ K * B := by rw [Real.log_pow, Real.log_exp]

lemma w454394 {K : Type} [Field K] [NumberField K] {ι : Type}
    [Finite ι] (x : ι → K) (hx : ∀ i, IsIntegral ℤ (x i)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (φ : K →+* ℂ) i, ‖φ (x i)‖ ≤ Real.exp B) : logHeight x ≤ finrank ℚ K * B := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [logHeight_zero]
    positivity
  have hfin : ∀ w : FinitePlace K, (⨆ i, w (x i)) ≤ 1 := fun w => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K w.maximalIdeal ⟨x i, hx i⟩
  have w494229 : ∀ w : FinitePlace K, 0 ≤ (⨆ i, w (x i)) := fun w =>
    Real.iSup_nonneg fun i => apply_nonneg _ _
  have w728137 : (∏ᶠ w : FinitePlace K, ⨆ i, w (x i)) ≤ 1 := by
    by_cases hs : (Function.mulSupport fun w : FinitePlace K => ⨆ i, w (x i)).Finite
    · rw [finprod_eq_prod _ hs]
      exact Finset.prod_le_one₀ (fun w _ => w494229 w) (fun w _ => hfin w)
    · rw [finprod_of_infinite_mulSupport hs]
  have w573381 : ∀ v : InfinitePlace K, (⨆ i, v (x i)) ≤ Real.exp B := fun v =>
    Real.iSup_le (fun i => by rw [← InfinitePlace.norm_embedding_eq]; exact h _ i)
      (Real.exp_pos B).le
  have w075085 : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ≤ Real.exp B ^ finrank ℚ K := by
    calc ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult
        ≤ ∏ v : InfinitePlace K, Real.exp B ^ v.mult := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) (fun v _ => ?_)
          · exact pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _
          · exact pow_le_pow_left₀ (Real.iSup_nonneg fun i => apply_nonneg _ _) (w573381 v) _
      _ = Real.exp B ^ finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hm : mulHeight x ≤ Real.exp B ^ finrank ℚ K := by
    rw [NumberField.mulHeight_eq hx0]
    calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ w : FinitePlace K, ⨆ i, w (x i)
        ≤ (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * 1 := by
          gcongr
          exact Finset.prod_nonneg fun v _ =>
            pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg _ _) _
      _ ≤ Real.exp B ^ finrank ℚ K := by rw [mul_one]; exact w075085
  calc logHeight x = Real.log (mulHeight x) := rfl
    _ ≤ Real.log (Real.exp B ^ finrank ℚ K) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight x)) hm
    _ = finrank ℚ K * B := by rw [Real.log_pow, Real.log_exp]

lemma w911407 {K : Type} [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace K, Real.posLog (w (n : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace K, Real.posLog (w (n : K)) = Real.log n := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg n)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

lemma w754421 {σ K : Type} [Field K] (w : σ → ℕ) {m : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w m) (c : K) (z : σ → K) :
    aeval (fun v => c ^ w v * z v) P = c ^ m * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : Finsupp.weight w e = m := hP (mem_support_iff.mp he)
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

lemma w946248 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.w346830 s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.w071940 t y) (𝒞.W f) := by
  have h : 𝒞.w346830 s t y = fun v => algebraMap L L' s ^ (Sum.elim (fun _ => 1) 𝒞.wt v) *
      𝒞.w071940 t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.w346830, Cone.w071940, map_mul]
  rw [h]
  exact w754421 _ (𝒞.w945878 f) _ _

lemma w845701 {σ K : Type} [Field K] (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ v, IsIntegral ℤ (x v)) : IsIntegral ℤ (aeval x P) := by
  have hmem : aeval x P ∈ Algebra.adjoin ℤ (Set.range x) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨P, rfl⟩
  have hle : Algebra.adjoin ℤ (Set.range x) ≤ integralClosure ℤ K :=
    Algebra.adjoin_le (by rintro _ ⟨v, rfl⟩; exact hx v)
  exact hle hmem

lemma w694409 {σ K : Type} [Fintype σ] [Field K] (φ : K →+* ℂ)
    (P : MvPolynomial σ ℤ) (x : σ → K) {M : ℝ} (hM : 1 ≤ M) (hx : ∀ v, ‖φ (x v)‖ ≤ M) :
    ‖φ (aeval x P)‖ ≤ (∑ e ∈ P.support, |(P.coeff e : ℝ)|) * M ^ P.totalDegree := by
  classical
  rw [aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  rw [map_mul, map_prod, norm_mul, norm_prod]
  have hc : ‖φ (algebraMap ℤ K (P.coeff e))‖ = |(P.coeff e : ℝ)| := by simp
  rw [hc]
  gcongr
  have w795580 : ∑ v, e v ≤ P.totalDegree := by
    have := le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  calc ∏ v, ‖φ (x v ^ e v)‖ ≤ ∏ v, M ^ e v := by
        gcongr with v
        rw [map_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hx v) _
    _ = M ^ (∑ v, e v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ M ^ P.totalDegree := pow_le_pow_right₀ hM w795580

lemma w074167 {H : ℝ} (hH : 0 ≤ H) :
    ∃ N : ℕ, 0 < N ∧ Real.exp H ≤ N ∧ (N : ℝ) ≤ Real.exp (H + 1) := by
  refine ⟨⌈Real.exp H⌉₊, Nat.ceil_pos.mpr (Real.exp_pos H), Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have h2 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]
  nlinarith

lemma w226675 {K : Type} [Field K] [CharZero K] {θ : K}
    (h : IntermediateField.adjoin ℚ {θ} = ⊤) {N : ℕ} (hN : N ≠ 0) :
    IntermediateField.adjoin ℚ {θ / N} = ⊤ := by
  rw [eq_top_iff, ← h, IntermediateField.adjoin_simple_le_iff]
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hθ : θ = (N : K) * (θ / N) := by field_simp
  have hmem : (N : K) * (θ / N) ∈ IntermediateField.adjoin ℚ {θ / (N : K)} :=
    mul_mem (natCast_mem _ N) (IntermediateField.mem_adjoin_simple_self ℚ _)
  rwa [← hθ] at hmem

lemma w548854 {z : ℂ} {a : ℝ} (h : Real.log ‖z‖ ≤ a) : ‖z‖ ≤ Real.exp a := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos a).le
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr h

lemma w102531 {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ Real.log ‖z‖) :
    Real.exp a ≤ ‖z‖ := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · rw [← h0, Real.log_zero] at h; linarith
  · calc Real.exp a ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr h
      _ = ‖z‖ := Real.exp_log hpos

lemma w434789 {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hgen : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) {H c : ℝ} (hc : c < H)
    (h1 : ∀ φ : K →+* ℂ, Real.log ‖φ θ‖ ≤ H + c)
    (h2 : ∀ φ ψ : K →+* ℂ, φ ≠ ψ → H - c ≤ Real.log ‖φ θ - ψ θ‖)
    (h3 : logHeight ![(1 : K), θ] ≤ finrank ℚ K * (H + c)) {N : ℕ} (w595136 : 0 < N)
    (hN1 : Real.exp H ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) :
    IntermediateField.adjoin ℚ {(θ : K) / N} = ⊤ ∧ (∀ φ : K →+* ℂ, ‖φ ((θ : K) / N)‖ ≤ Real.exp c) ∧
      (∀ φ ψ : K →+* ℂ, φ ≠ ψ → Real.exp (-(c + 1)) ≤ ‖φ ((θ : K) / N) - ψ ((θ : K) / N)‖) ∧
      logHeight ![(1 : K), (θ : K) / N] ≤ finrank ℚ K * (2 * H + c + 1) := by
  have w128625 : (0 : ℝ) < N := by exact_mod_cast w595136
  have w052339 : N ≠ 0 := w595136.ne'
  have hnorm : ∀ φ : K →+* ℂ, ∀ z : K, ‖φ (z / N)‖ = ‖φ z‖ / N := by
    intro φ z
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
  refine ⟨w226675 hgen w052339, ?_, ?_, ?_⟩
  · intro φ
    rw [hnorm, div_le_iff₀ w128625]
    calc ‖φ θ‖ ≤ Real.exp (H + c) := w548854 (h1 φ)
      _ = Real.exp c * Real.exp H := by rw [Real.exp_add]; ring
      _ ≤ Real.exp c * N := by gcongr
  · intro φ ψ hφψ
    have hsub : φ ((θ : K) / N) - ψ ((θ : K) / N) = (φ θ - ψ θ) / N := by
      rw [map_div₀, map_div₀, map_natCast, map_natCast, sub_div]
    rw [hsub, norm_div, Complex.norm_natCast, le_div_iff₀ w128625]
    have w800715 : Real.exp (H - c) ≤ ‖φ θ - ψ θ‖ :=
      w102531 (by linarith) (h2 φ ψ hφψ)
    calc Real.exp (-(c + 1)) * N ≤ Real.exp (-(c + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - c) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := w800715
  · have w587115 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp w128625]; exact hN2
    have w221939 : ∀ x : K, logHeight ![(1 : K), x] = logHeight₁ x := by
      intro x; rw [logHeight_swap, logHeight₁_eq_logHeight]
    rw [w221939] at h3 ⊢
    rw [div_eq_mul_inv]
    have hinv : logHeight₁ ((N : K)⁻¹) ≤ finrank ℚ K * Real.log N := by
      rw [logHeight₁_inv]; exact w911407 N w052339
    have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
    calc logHeight₁ ((θ : K) * (N : K)⁻¹) ≤ logHeight₁ (θ : K) + logHeight₁ ((N : K)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ finrank ℚ K * (H + c) + finrank ℚ K * (H + 1) := by
          gcongr
          exact hinv.trans (by gcongr)
      _ = finrank ℚ K * (2 * H + c + 1) := by ring

lemma w621120 (𝒞 : Cone) {L' : Type} [Field L'] (φ : L' →+* ℂ)
    (x : 𝒞.θ ⊕ 𝒞.η → L') {w632472 : ℝ} (w660189 : 0 ≤ w632472) (hx : ∀ v, ‖φ (x v)‖ ≤ Real.exp w632472)
    (f : 𝒞.Φ) :
    ‖φ (aeval x (𝒞.W f))‖ ≤ Real.exp (Real.log
      ((∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)|) + 1) +
        w632472 * ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ)) := by
  have w713790 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := w694409 φ (𝒞.W f) x (Real.one_le_exp w660189) hx
  have hs : ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.single_le_sum (f := fun f => ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ f)
  have w375690 : ((𝒞.W f).totalDegree : ℝ) ≤ ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ) := by
    have := Finset.single_le_sum (f := fun f => (𝒞.W f).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
    exact_mod_cast this
  have hp : Real.exp w632472 ^ (𝒞.W f).totalDegree ≤
      Real.exp (w632472 * ((∑ f, (𝒞.W f).totalDegree : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left w375690 w660189)
  rw [Real.exp_add, Real.exp_log (by linarith)]
  exact h1.trans (mul_le_mul (by linarith) hp (by positivity) (by linarith))

lemma w559636 (𝒞 : Cone) {L' : Type} [Field L'] [NumberField L']
    (x w541791 : 𝒞.θ ⊕ 𝒞.η → L') {N : ℕ} (w595136 : 0 < N) {H w351293 : ℝ} (hH : 0 ≤ H) (w524708 : 0 ≤ w351293)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hxt : ∀ v, IsIntegral ℤ (w541791 v))
    (hW : ∀ f, aeval w541791 (𝒞.W f) = (N : L') ^ 𝒞.k₁ * aeval x (𝒞.W f))
    (hb : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval x (𝒞.W f))‖ ≤ Real.exp w351293) :
    (∀ f, logHeight₁ (aeval x (𝒞.W f)) ≤ finrank ℚ L' * (2 * 𝒞.k₁ * (H + 1) + w351293)) ∧
      logHeight (fun f => aeval x (𝒞.W f)) ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1) + w351293) := by
  have w052339 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr w595136.ne'
  have w812651 : (0 : ℝ) < N := by exact_mod_cast w595136
  have w587115 : Real.log N ≤ H + 1 := by rw [Real.log_le_iff_le_exp w812651]; exact hN2
  have w532320 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
  have w004928 : ∀ f, IsIntegral ℤ (aeval w541791 (𝒞.W f)) := fun f => w845701 _ _ hxt
  have w563203 : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval w541791 (𝒞.W f))‖ ≤ Real.exp (𝒞.k₁ * (H + 1) + w351293) := by
    intro φ f
    rw [hW, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
      Real.exp_add]
    have : (N : ℝ) ^ 𝒞.k₁ ≤ Real.exp (𝒞.k₁ * (H + 1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ w812651.le hN2 _
    exact mul_le_mul this (hb φ f) (norm_nonneg _) (Real.exp_pos _).le
  have w064433 : 0 ≤ (𝒞.k₁ : ℝ) * (H + 1) + w351293 := by positivity
  refine ⟨fun f => ?_, ?_⟩
  · have e : aeval x (𝒞.W f) = aeval w541791 (𝒞.W f) * ((N : L') ^ 𝒞.k₁)⁻¹ := by
      rw [hW]; field_simp
    rw [e]
    have h1 := w103100 (w004928 f) w064433 (fun φ => w563203 φ f)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.k₁)⁻¹) ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := w911407 (K := L') N w595136.ne'
      calc (𝒞.k₁ : ℝ) * logHeight₁ (N : L') ≤ 𝒞.k₁ * (finrank ℚ L' * Real.log N) :=
            mul_le_mul_of_nonneg_left h3 w532320
        _ ≤ 𝒞.k₁ * (finrank ℚ L' * (H + 1)) := by gcongr
        _ = finrank ℚ L' * (𝒞.k₁ * (H + 1)) := by ring
    calc logHeight₁ (aeval w541791 (𝒞.W f) * ((N : L') ^ 𝒞.k₁)⁻¹)
        ≤ logHeight₁ (aeval w541791 (𝒞.W f)) + logHeight₁ (((N : L') ^ 𝒞.k₁)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ finrank ℚ L' * (𝒞.k₁ * (H + 1) + w351293) + finrank ℚ L' * (𝒞.k₁ * (H + 1)) :=
          add_le_add h1 h2
      _ = finrank ℚ L' * (2 * 𝒞.k₁ * (H + 1) + w351293) := by ring
  · have e : (fun f => aeval x (𝒞.W f)) = ((N : L') ^ 𝒞.k₁)⁻¹ • fun f => aeval w541791 (𝒞.W f) := by
      funext f; rw [Pi.smul_apply, hW, smul_eq_mul]; field_simp
    rw [e, logHeight_smul_eq_logHeight _ (inv_ne_zero (pow_ne_zero _ w052339))]
    exact w454394 _ w004928 w064433 w563203

lemma w446469 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {d : ℕ} (w795580 : finrank ℚ L' ≤ d) {K w359147 T ht : ℝ} (hT : 1 ≤ T)
    (w774704 : ht + finrank ℚ L = finrank ℚ L * T)
    (hdisc : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * T)
    (hCD : Real.log |(discr L' : ℝ)| ≤
      finrank L L' * Real.log |(discr L : ℝ)| + w359147 * (ht + finrank ℚ L)) :
    finrank ℚ L ≤ d ∧ Real.log |(discr L : ℝ)| ≤ d * (|K| + |w359147|) * T ∧
      Real.log |(discr L' : ℝ)| ≤ d * (|K| + |w359147|) * T := by
  have w607361 : 0 < finrank ℚ L := Module.finrank_pos
  have w979098 : 0 < finrank ℚ L' := Module.finrank_pos
  have w102971 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have w975158 : 0 < finrank L L' := by
    rcases Nat.eq_zero_or_pos (finrank L L') with h | h
    · rw [h, mul_zero] at w102971; omega
    · exact h
  have w734074 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← w102971]; exact Nat.le_mul_of_pos_right _ w975158
  have w244574 : finrank ℚ L ≤ d := w734074.trans w795580
  have w028555 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast w244574
  have w890607 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast w795580
  have w144853 : (finrank ℚ L : ℝ) * (finrank L L' : ℝ) = finrank ℚ L' := by exact_mod_cast w102971
  have w268901 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast w607361
  have w404670 : 0 ≤ T := by linarith
  have w640988 : Real.log |(discr L : ℝ)| ≤ finrank ℚ L * (K * T) := by
    rw [div_le_iff₀ w268901] at hdisc
    linarith
  have w040200 : K * T ≤ |K| * T := mul_le_mul_of_nonneg_right (le_abs_self K) w404670
  have w246767 : (finrank ℚ L : ℝ) * (|K| * T) ≤ d * (|K| * T) :=
    mul_le_mul_of_nonneg_right w028555 (by positivity)
  have w974789 : 0 ≤ (d : ℝ) * (|w359147| * T) := by positivity
  have w209604 : (d : ℝ) * (|K| + |w359147|) * T = d * (|K| * T) + d * (|w359147| * T) := by ring
  refine ⟨w244574, ?_, ?_⟩
  · have : (finrank ℚ L : ℝ) * (K * T) ≤ finrank ℚ L * (|K| * T) :=
      mul_le_mul_of_nonneg_left w040200 (by positivity)
    linarith
  · have h1 : (finrank L L' : ℝ) * Real.log |(discr L : ℝ)| ≤ finrank ℚ L' * (|K| * T) := by
      calc (finrank L L' : ℝ) * Real.log |(discr L : ℝ)|
          ≤ finrank L L' * (finrank ℚ L * (|K| * T)) := by
            gcongr
            exact w640988.trans (mul_le_mul_of_nonneg_left w040200 (by positivity))
        _ = finrank ℚ L' * (|K| * T) := by rw [← w144853]; ring
    have h2 : (finrank ℚ L' : ℝ) * (|K| * T) ≤ d * (|K| * T) :=
      mul_le_mul_of_nonneg_right w890607 (by positivity)
    have h3 : w359147 * (ht + finrank ℚ L) ≤ d * (|w359147| * T) := by
      rw [w774704]
      calc w359147 * (finrank ℚ L * T) ≤ |w359147| * (finrank ℚ L * T) :=
            mul_le_mul_of_nonneg_right (le_abs_self w359147) (by positivity)
        _ ≤ |w359147| * (d * T) := by gcongr
        _ = d * (|w359147| * T) := by ring
    linarith

lemma w141432 (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η) :
    (𝒞.v668546 v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
  rcases v with a | j
  · simp only [Cone.v668546, Sum.elim_inl, Nat.cast_one, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · simp only [Cone.v668546, Sum.elim_inr]
    have := Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)
    linarith

end w439130.w611278
