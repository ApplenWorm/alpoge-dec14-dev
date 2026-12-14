module
public import P.M01166

public section

namespace w439130.w250134.v370472

open NumberField Real

private lemma w923108 {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) :
    w (Ideal.absNorm w.maximalIdeal.asIdeal : F) ≤
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  set N := Ideal.absNorm w.maximalIdeal.asIdeal
  have hN : 1 < N := HeightOneSpectrum.one_lt_absNorm _
  have hx : (N : 𝓞 F) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  have hlt : w (N : F) < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal (N : 𝓞 F)).2 (Ideal.absNorm_mem _)
    rwa [map_natCast, FinitePlace.norm_embedding_eq] at this
  push_cast at h
  set k := multiplicity w.maximalIdeal.asIdeal (Ideal.span {(N : 𝓞 F)})
  have hk : k ≠ 0 := by
    rintro hk
    simp [hk] at h
    simp [h] at hlt
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  change w (N : F) * (N : ℝ) ^ k = 1 at h
  rw [eq_inv_of_mul_eq_one_left h]
  exact inv_anti₀ (by positivity) (le_self_pow₀ hN1 hk)

private lemma w479527 {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (k : ℕ) : w (k : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_natCast_le_one _ _ k

private lemma w387485 {F : Type} [Field F] [NumberField F] {y : F} (hy : y ≠ 0)
    (S : Finset (FinitePlace F)) :
    ∑ w ∈ S, log⁺ (w y) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w y) := by
  classical
  have hfin : (Function.mulSupport fun w : FinitePlace F ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hs : (Function.support fun w : FinitePlace F ↦ log⁺ (w y)) ⊆ ↑(S ∪ hfin.toFinset) := by
    intro w hw
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    refine Or.inr (Function.mem_mulSupport.2 fun h ↦ hw ?_)
    simp [h]
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun _ _ _ ↦ posLog_nonneg

private lemma w456130 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) (S : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, |log (v x)| + ∑ w ∈ S, |log (w x)| ≤
      2 * Height.logHeight₁ x := by
  have h1 := logHeight₁_eq x
  have h2 := logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at h2
  have hinf : ∑ v : InfinitePlace F, |log (v x)| ≤
      ∑ v : InfinitePlace F, v.mult * log⁺ (v x) +
        ∑ v : InfinitePlace F, v.mult * log⁺ (v x⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [map_inv₀, abs_log_eq_posLog_add_posLog_inv, ← mul_add]
    exact le_mul_of_one_le_left (add_nonneg posLog_nonneg posLog_nonneg) InfinitePlace.one_le_mult
  have hS : ∑ w ∈ S, |log (w x)| = ∑ w ∈ S, log⁺ (w x) + ∑ w ∈ S, log⁺ (w x⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_inv₀, abs_log_eq_posLog_add_posLog_inv]
  linarith [w387485 hx S, w387485 (inv_ne_zero hx) S]

theorem w928177 : w986423 := by
  intro F _ _ μ _ x S C₁ J R n hR hn hx hh
  classical
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  set N : FinitePlace F → ℕ := fun w ↦ Ideal.absNorm w.maximalIdeal.asIdeal
  have hN (w : FinitePlace F) : 1 < N w := HeightOneSpectrum.one_lt_absNorm _
  have w595136 (w : FinitePlace F) : (0 : ℝ) < N w := by exact_mod_cast (hN w).trans' one_pos
  have w587115 (w : FinitePlace F) : 0 < log (N w) := log_pos (by exact_mod_cast hN w)
  set a : FinitePlace F → ℝ := fun w ↦ ∑ m, |log (w (x m))| with ha
  set k : FinitePlace F → ℕ := fun w ↦ ⌊a w / (R * log (N w))⌋₊ + 1 with hk
  set M := ∑ v : InfinitePlace F, ∑ m, |log (v (x m))| with hM
  set q := ⌈exp (M / R)⌉₊ + 1 with hq
  have ha0 (w : FinitePlace F) : 0 ≤ a w := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hka (w : FinitePlace F) : a w < R * k w * log (N w) := by
    have := Nat.lt_floor_add_one (a w / (R * log (N w)))
    rw [div_lt_iff₀ (mul_pos hR' (w587115 w))] at this
    push_cast [hk]
    linarith
  have w777486 (w : FinitePlace F) : k w * log (N w) ≤ a w / R + log (N w) := by
    have := Nat.floor_le (div_nonneg (ha0 w) (mul_pos hR' (w587115 w)).le)
    rw [le_div_iff₀ (mul_pos hR' (w587115 w))] at this
    have h2 : (⌊a w / (R * log (N w))⌋₊ : ℝ) * log (N w) ≤ a w / R := by
      rw [le_div_iff₀ hR']
      calc _ = (⌊a w / (R * log (N w))⌋₊ : ℝ) * (R * log (N w)) := by ring
        _ ≤ a w := this
    push_cast [hk]
    linarith
  have w354342 : 1 ≤ exp (M / R) := one_le_exp (div_nonneg (by positivity) hR'.le)
  have w094685 : exp (M / R) ≤ q := by
    push_cast [hq]
    linarith [Nat.le_ceil (exp (M / R))]
  have hq3 : (q : ℝ) ≤ 3 * exp (M / R) := by
    push_cast [hq]
    linarith [Nat.ceil_lt_add_one (exp_pos (M / R)).le]
  have w423175 : 2 ≤ q := by
    have := Nat.ceil_pos.2 (exp_pos (M / R))
    omega
  set P := ∏ w ∈ S, N w ^ k w with hP
  have hP0 : 0 < P := Finset.prod_pos fun w _ ↦ pow_pos ((hN w).trans' one_pos) _
  have hU : 0 < q * n * P := by positivity
  refine ⟨q * n * P, hU, Dvd.intro (q * P) (by ring), fun w hw ↦ ?_, fun v ↦ ?_, ?_⟩
  · have w616946 : w ((q * n * P : ℕ) : F) ≤ ((N w : ℝ) ^ k w)⁻¹ := by
      have hsplit := Finset.mul_prod_erase S (fun w' ↦ w (N w' : F) ^ k w') hw
      have w220781 : ∏ w' ∈ S.erase w, w (N w' : F) ^ k w' ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
          fun w' _ ↦ pow_le_one₀ (by positivity) (w479527 w _)
      have w226332 : w (N w : F) ^ k w ≤ ((N w : ℝ) ^ k w)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (w923108 w) _
      simp only [hP, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, map_mul, map_prod, map_pow]
      rw [← hsplit]
      have := w479527 w q
      have := w479527 w n
      calc w (q : F) * w (n : F) * (w (N w : F) ^ k w * ∏ w' ∈ S.erase w, w (N w' : F) ^ k w')
          ≤ 1 * 1 * (w (N w : F) ^ k w * 1) := by gcongr
        _ ≤ ((N w : ℝ) ^ k w)⁻¹ := by simpa using w226332
    have hpos : 0 < w ((q * n * P : ℕ) : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hU.ne')
    have w624311 : 1 < (N w : ℝ) ^ k w :=
      one_lt_pow₀ (by exact_mod_cast hN w) (Nat.succ_ne_zero _)
    have hlt : w ((q * n * P : ℕ) : F) < 1 := w616946.trans_lt (inv_lt_one_of_one_lt₀ w624311)
    refine ⟨hlt, fun m ↦ ?_⟩
    have w463900 : k w * log (N w) ≤ |log (w ((q * n * P : ℕ) : F))| := by
      rw [abs_of_neg (log_neg hpos hlt), ← log_pow, le_neg, ← log_inv]
      exact log_le_log hpos w616946
    have hm : |log (w (x m))| ≤ a w := Finset.single_le_sum (f := fun m ↦ |log (w (x m))|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)
    nlinarith [hka w]
  · rw [InfinitePlace.map_natCast]
    have w908310 : (q : ℝ) ≤ ((q * n * P : ℕ) : ℝ) := by
      rw [mul_assoc]
      exact_mod_cast Nat.le_mul_of_pos_right q (Nat.mul_pos hn hP0)
    have w801041 : (2 : ℝ) ≤ q := by exact_mod_cast w423175
    refine ⟨by linarith, fun m ↦ ?_⟩
    have hm : |log (v (x m))| ≤ M := by
      refine (Finset.single_le_sum (f := fun m ↦ |log (v (x m))|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ m)).trans ?_
      exact Finset.single_le_sum (f := fun v : InfinitePlace F ↦ ∑ m, |log (v (x m))|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
    have : M / R ≤ log ((q * n * P : ℕ) : ℝ) := by
      rw [← log_exp (M / R)]
      exact log_le_log (exp_pos _) (w094685.trans w908310)
    rw [div_le_iff₀ hR'] at this
    linarith
  · have hsum : M + ∑ w ∈ S, a w ≤ 2 * Fintype.card μ * C₁ * J := by
      have key : M + ∑ w ∈ S, a w =
          ∑ m, (∑ v : InfinitePlace F, |log (v (x m))| + ∑ w ∈ S, |log (w (x m))|) := by
        rw [Finset.sum_add_distrib, hM, Finset.sum_comm, ha, Finset.sum_comm (s := S)]
      rw [key]
      calc _ ≤ ∑ m : μ, 2 * (C₁ * J) := Finset.sum_le_sum fun m _ ↦
            (w456130 (hx m) S).trans (by linarith [hh m])
        _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
    have w977939 : log ((q * n * P : ℕ) : ℝ) =
        log q + log n + ∑ w ∈ S, k w * log (N w) := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast [hP]
      rw [log_mul (mul_ne_zero hq' hn') (Finset.prod_ne_zero_iff.2 fun w _ ↦
        pow_ne_zero _ (w595136 w).ne'), log_mul hq' hn', log_prod fun w _ ↦
        pow_ne_zero _ (w595136 w).ne']
      simp [log_pow]
    have w142431 : log q ≤ M / R + log 3 := by
      calc log q ≤ log (3 * exp (M / R)) := log_le_log (by positivity) hq3
        _ = M / R + log 3 := by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; ring
    have w988464 : ∑ w ∈ S, k w * log (N w) ≤ (∑ w ∈ S, a w) / R + ∑ w ∈ S, log (N w) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun w _ ↦ w777486 w
    have w157548 : (M + ∑ w ∈ S, a w) / R ≤ 2 * Fintype.card μ * C₁ * J / R :=
      div_le_div_of_nonneg_right hsum hR'.le
    rw [w977939]
    rw [add_div] at w157548
    linarith

end w439130.w250134.v370472
