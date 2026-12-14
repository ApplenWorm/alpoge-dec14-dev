import P.M52151

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w754757

open Finset

variable {K : Type*} [Field K] [NumberField K]

theorem w671160 {x : K} {B : ℝ} (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h (Classical.arbitrary _))
  exact (pi_norm_le_iff_of_nonneg hB).2 fun φ => by rw [canonicalEmbedding.apply_at]; exact h φ

theorem w208622 {x : K} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℝ) ≤ house x ^ finrank ℚ K ∧ ∃ c : K, IsIntegral ℤ c ∧ x * c = n := by
  set a : 𝓞 K := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h => h0 (congrArg (fun t : 𝓞 K => (t : K)) h)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨Ideal.absNorm (Ideal.span {a}), ?_, ?_, c, c.isIntegral_coe, ?_⟩
  · rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ha
  · rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have e : ((Algebra.norm ℤ a : ℤ) : ℝ) = ((Algebra.norm ℚ x : ℚ) : ℝ) := by
      change _ = ((Algebra.norm ℚ (a : K) : ℚ) : ℝ)
      rw [← Algebra.coe_norm_int]
      push_cast
      rfl
    obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have hd : 0 < finrank ℚ K := finrank_pos
    calc |((Algebra.norm ℤ a : ℤ) : ℝ)| = ‖Algebra.norm ℚ x‖ := by
          rw [e, ← Rat.norm_cast_real, Real.norm_eq_abs]
      _ ≤ ‖φ x‖ * house x ^ (finrank ℚ K - 1) := norm_norm_le_norm_mul_house_pow x φ
      _ ≤ house x * house x ^ (finrank ℚ K - 1) := by
          exact mul_le_mul_of_nonneg_right (norm_embedding_le_house x φ) (pow_nonneg (house_nonneg x) _)
      _ = house x ^ finrank ℚ K := by
          rw [← pow_succ']
          congr 1
          omega
  · have h := congrArg (fun t : 𝓞 K => (t : K)) hc
    push_cast at h
    rw [mul_comm]
    exact h


theorem v087682 (x : K) : Algebra.natDenominator x ≠ 0 :=
  IsAlgebraic.natDenominator_ne_zero ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x))

theorem w303803 {M : InfinitePlace K → ℝ} {N t : ℝ} (hN : 0 ≤ N) (hM : ∀ v, N ≤ M v) (w : InfinitePlace K)
    (ht : 0 ≤ t) (hw : t ≤ M w) : N ^ finrank ℚ K * t ≤ N * ∏ v, M v ^ v.mult := by
  classical
  have hk : w.mult = (w.mult - 1) + 1 := (Nat.sub_add_cancel w.mult_pos).symm
  rw [← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_erase_mul _ _ (mem_univ w),
    ← prod_erase_mul _ _ (mem_univ w), hk, pow_succ, pow_succ]
  have h1 : ∏ v ∈ univ.erase w, N ^ v.mult ≤ ∏ v ∈ univ.erase w, M v ^ v.mult :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg hN _) fun v _ => pow_le_pow_left₀ hN (hM v) _
  have h2 : N ^ (w.mult - 1) ≤ M w ^ (w.mult - 1) := pow_le_pow_left₀ hN (hM w) _
  have h0 : 0 ≤ ∏ v ∈ univ.erase w, N ^ v.mult := prod_nonneg fun v _ => pow_nonneg hN _
  have w869803 : 0 ≤ M w := hN.trans (hM w)
  have h3 : 0 ≤ ∏ v ∈ univ.erase w, M v ^ v.mult := prod_nonneg fun v _ => pow_nonneg (hN.trans (hM v)) _
  have h4 : 0 ≤ (∏ v ∈ univ.erase w, M v ^ v.mult) * M w ^ (w.mult - 1) := mul_nonneg h3 (pow_nonneg w869803 _)
  calc (∏ v ∈ univ.erase w, N ^ v.mult) * (N ^ (w.mult - 1) * N) * t
      = N * ((∏ v ∈ univ.erase w, N ^ v.mult) * N ^ (w.mult - 1) * t) := by ring
    _ ≤ N * ((∏ v ∈ univ.erase w, M v ^ v.mult) * M w ^ (w.mult - 1) * M w) := by
      gcongr
    _ = N * ((∏ v ∈ univ.erase w, M v ^ v.mult) * (M w ^ (w.mult - 1) * M w)) := by ring

theorem w374898 {κ : Type} [Finite κ] {y : κ → K} (hy : y ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ ∀ φ : K →+* ℂ, ‖φ (d * y i)‖ ≤ mulHeight y := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hy
  replace hb₀ : y b₀ ≠ 0 := hb₀
  set r : κ → K := fun b => y b / y b₀ with hr
  set N : ℕ := ∏ b, Algebra.natDenominator (r b)
  have w595136 : N ≠ 0 := prod_ne_zero_iff.2 fun b _ => v087682 (r b)
  have w076243 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 w595136
  have hint (b : κ) : IsIntegral ℤ ((N : K) * r b) := by
    rw [← nsmul_eq_mul]
    exact Algebra.natDenominator_dvd_iff.1 (dvd_prod_of_mem _ (mem_univ b))
  set a : κ → 𝓞 K := fun b => ⟨(N : K) * r b, hint b⟩
  have haK (b : κ) : (a b : K) = (N : K) * r b := rfl
  have hNO : (N : 𝓞 K) = a b₀ := by
    ext
    rw [haK, hr]
    simp [hb₀]
  set I : Ideal (𝓞 K) := Ideal.span (Set.range a)
  have hle : Ideal.span {(N : 𝓞 K)} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff, hNO]
    exact Ideal.subset_span ⟨b₀, rfl⟩
  obtain ⟨J, w513829⟩ := Ideal.dvd_iff_le.2 hle
  have w477261 : Ideal.absNorm (Ideal.span {(N : 𝓞 K)}) = N ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
      RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have hIJ : Ideal.absNorm I * Ideal.absNorm J = N ^ finrank ℚ K := by
    rw [← map_mul, ← w513829, w477261]
  have hc0 : Ideal.absNorm J ≠ 0 := by
    intro h
    rw [h, mul_zero] at hIJ
    exact pow_ne_zero _ w595136 hIJ.symm
  have ha0 : a ≠ 0 := by
    intro h
    have : (N : 𝓞 K) = 0 := by rw [hNO, h]; rfl
    exact w076243 (by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) this)
  have hF := absNorm_mul_finprod_finitePlace_eq_one ha0
  set F : ℝ := ∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K)
  have hc : (Ideal.absNorm J : ℝ) = (N : ℝ) ^ finrank ℚ K * F := by
    have : ((Ideal.absNorm I * Ideal.absNorm J : ℕ) : ℝ) = ((N ^ finrank ℚ K : ℕ) : ℝ) := by rw [hIJ]
    push_cast at this
    rw [← this, mul_comm (Ideal.absNorm I : ℝ), mul_assoc, hF, mul_one]
  have hmem (b : κ) : ∃ w : 𝓞 K, (Ideal.absNorm J : 𝓞 K) * a b = N * w := by
    have : (Ideal.absNorm J : 𝓞 K) * a b ∈ Ideal.span {(N : 𝓞 K)} := by
      rw [w513829, mul_comm I]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem J) (Ideal.subset_span ⟨b, rfl⟩)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨w, by rw [← hw, mul_comm]⟩
  have key (b : κ) : (Ideal.absNorm J : K) / y b₀ * y b = (Ideal.absNorm J : K) * (a b : K) / N := by
    rw [haK, hr]
    field_simp
  refine ⟨(Ideal.absNorm J : K) / y b₀, div_ne_zero (Nat.cast_ne_zero.2 hc0) hb₀, fun b => ?_⟩
  obtain ⟨w, hw⟩ := hmem b
  have hw' : (Ideal.absNorm J : K) / y b₀ * y b = (w : K) := by
    have h := congrArg (fun t : 𝓞 K => (t : K)) hw
    push_cast at h
    rw [key, h]
    field_simp
  refine ⟨hw' ▸ w.isIntegral_coe, fun φ => ?_⟩
  have hy' : (fun b => (a b : K)) = ((N : K) / y b₀) • y := by
    ext b
    rw [haK, hr, Pi.smul_apply, smul_eq_mul]
    ring
  have w581012 : (fun b => (a b : K)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero (div_ne_zero w076243 hb₀) hy
  have hH : mulHeight y = (∏ v : InfinitePlace K, (⨆ i, v (a i : K)) ^ v.mult) * F := by
    rw [← mulHeight_smul_eq_mulHeight y (div_ne_zero w076243 hb₀), ← hy', NumberField.mulHeight_eq w581012]
  set M : InfinitePlace K → ℝ := fun v => ⨆ i, v (a i : K) with w357003
  have hM (v : InfinitePlace K) : (N : ℝ) ≤ M v := by
    refine Finite.le_ciSup_of_le b₀ (le_of_eq ?_)
    rw [← hNO]
    simp
  have hwb : ‖φ (a b : K)‖ ≤ M (InfinitePlace.mk φ) := by
    rw [← InfinitePlace.apply]
    exact Finite.le_ciSup_of_le b (le_refl _)
  have hF0 : 0 ≤ F := finprod_nonneg fun _ => Real.iSup_nonneg_of_nonnegHomClass ..
  have hP := w303803 (Nat.cast_nonneg N) hM (InfinitePlace.mk φ) (norm_nonneg _) hwb
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero w595136
  rw [key, map_div₀, map_mul, map_natCast, map_natCast, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, hc, hH, div_le_iff₀ w128625]
  calc (N : ℝ) ^ finrank ℚ K * F * ‖φ (a b : K)‖ = F * ((N : ℝ) ^ finrank ℚ K * ‖φ (a b : K)‖) := by ring
    _ ≤ F * ((N : ℝ) * ∏ v, M v ^ v.mult) := by gcongr
    _ = (∏ v : InfinitePlace K, (⨆ i, v (a i : K)) ^ v.mult) * F * N := by rw [w357003]; ring

end w754757

theorem clear : v462320 := by
  intro L _ κ _ y
  refine ⟨fun hy => ?_, fun H hH h => ?_⟩
  · obtain ⟨d, hd, hi⟩ := w754757.w374898 hy
    refine ⟨d, hd, fun i => ⟨(hi i).1, ?_⟩⟩
    have h1 : 1 ≤ mulHeight y := one_le_mulHeight y
    calc house (d * y i) ≤ mulHeight y := w754757.w671160 (hi i).2
      _ ≤ mulHeight y ^ 2 := le_self_pow₀ h1 two_ne_zero
      _ = Real.exp (2 * logHeight y) := by
        rw [logHeight_eq_log_mulHeight, show (2 : ℝ) * Real.log (mulHeight y) = Real.log (mulHeight y ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (mulHeight_pos y) 2)]
  · have ex (i : κ) : ∃ n : ℕ, n ≠ 0 ∧ Real.log n ≤ finrank ℚ L * H ∧
        (y i ≠ 0 → ∃ c : L, IsIntegral ℤ c ∧ y i * c = n) := by
      by_cases h0 : y i = 0
      · exact ⟨1, one_ne_zero, by simpa using mul_nonneg (Nat.cast_nonneg (finrank ℚ L)) hH,
          fun h => absurd h0 h⟩
      obtain ⟨n, hn, hb, c, hc, he⟩ := w754757.w208622 (h i).1 h0
      have hh : 0 < house (y i) := zero_lt_one.trans_le (one_le_house_of_isIntegral (h i).1 h0)
      refine ⟨n, hn, ?_, fun _ => ⟨c, hc, he⟩⟩
      calc Real.log n ≤ Real.log (house (y i) ^ finrank ℚ L) :=
            Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hb
        _ = finrank ℚ L * Real.log (house (y i)) := Real.log_pow _ _
        _ ≤ finrank ℚ L * H := by
            gcongr
            exact (Real.log_le_log hh (h i).2).trans_eq (Real.log_exp H)
    choose n hn w463900 w157548 using ex
    refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => hn i, ?_, fun i hi => ?_⟩
    · rw [Nat.cast_prod, Real.log_prod fun i _ => by exact_mod_cast hn i]
      calc ∑ i, Real.log (n i) ≤ ∑ _i : κ, (finrank ℚ L * H : ℝ) := Finset.sum_le_sum fun i _ => w463900 i
        _ = Fintype.card κ * (finrank ℚ L * H) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · classical
      obtain ⟨c, hc, he⟩ := w157548 i hi
      set e : L := c * ∏ j ∈ Finset.univ.erase i, (n j : L) with w878028
      have hL : y i * e = ((∏ j, n j : ℕ) : L) := by
        rw [w878028, ← mul_assoc, he, Nat.cast_prod, Finset.mul_prod_erase _ (fun j => (n j : L)) (Finset.mem_univ i)]
      have hint : IsIntegral ℤ e :=
        hc.mul (IsIntegral.prod _ fun j _ => by simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (n j : ℤ))))
      refine ⟨(e : w340002), ?_, ?_⟩
      · exact hint.map (L.val.restrictScalars ℤ)
      · have := congrArg (fun t : L => (t : w340002)) hL
        push_cast at this
        rw [Nat.cast_prod]
        exact this


end w595962.v274497
