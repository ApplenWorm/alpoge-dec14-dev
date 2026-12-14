module
public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real NumberField IsDedekindDomain Module w351061 Height

private lemma w307462 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ (J.factorial : ℤ) := by
  induction J generalizing k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.factorial_zero, Nat.cast_one, coeff_one]
    split_ifs <;> simp
  | succ J ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    cases k with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_mul, abs_neg]
      have h1 := ih 0
      have h2 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      rw [h2]
      nlinarith [abs_nonneg ((∏ i ∈ range J, (X - C (i : ℤ))).coeff 0),
        (Nat.cast_nonneg (J.factorial) : (0 : ℤ) ≤ J.factorial)]
    | succ k =>
      rw [coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : |((J : ℤ))| = J := abs_of_nonneg (Nat.cast_nonneg J)
      calc |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k -
            (∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)|
          ≤ |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| +
            |(∏ i ∈ range J, (X - C (i : ℤ))).coeff (k + 1) * (J : ℤ)| := abs_sub _ _
        _ ≤ (J.factorial : ℤ) + (J.factorial : ℤ) * J := by
          rw [abs_mul, h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg J))
        _ = ((J : ℤ) + 1) * J.factorial := by ring

private lemma w903381 (J k : ℕ) :
    |(∏ i ∈ range J, (X - C (i : ℤ))).coeff k| ≤ ((J ^ J : ℕ) : ℤ) :=
  (w307462 J k).trans (by exact_mod_cast Nat.factorial_le_pow J)

variable {K : Type} [Field K] [NumberField K]

private def w429849 (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def w177803 (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma w841836 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma w742971 (y : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ w429849 y v := by
  unfold w429849
  split_ifs
  exacts [(w841836 v).le, le_rfl]

private lemma w528793 (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ w177803 x v := by
  unfold w177803
  split_ifs
  exacts [(w841836 v).le, le_rfl]

private lemma w439925 {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma w606084 (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [w439925, zpow_natCast] at hmono
  have w107972 : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos w107972
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma w787505 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply w606084
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma w675905 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := w787505 v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma w678115 (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := w606084 v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma w707546 (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v w573381 ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at w573381 ⊢
  intro h1
  exact w573381 (by rw [h1, Real.posLog_one])

private lemma w709980 (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma w962591 {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    w429849 y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold w429849
  split_ifs with h
  · exact w675905 v hy h
  · exact Real.posLog_nonneg

private lemma w920018 (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    w177803 x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold w177803
  split_ifs with h
  · exact w678115 v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma w833055 {f g : HeightOneSpectrum (𝓞 K) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g :=
  fun v w573381 ↦ ((lt_of_le_of_ne (hf v) (Ne.symm w573381)).trans_le (h v)).ne'

private lemma w643773 {y : K} (hy : y ≠ 0) :
    (Function.support (w429849 y)).Finite :=
  (w707546 y⁻¹).subset
    (w833055 (w742971 y) (w962591 hy))

private lemma w082200 (x : K) : (Function.support (w177803 x)).Finite :=
  (w707546 x).subset (w833055 (w528793 x) (w920018 x))

private lemma w008304 {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, w429849 y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, w429849 y v
      ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (w643773 hy) (w707546 y⁻¹)
          (w962591 hy)
    _ ≤ logHeight₁ y⁻¹ := w709980 y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma w114738 (x : K) : ∑ᶠ v, w177803 x v ≤ logHeight₁ x :=
  (finsum_le_finsum (w082200 x) (w707546 x)
    (w920018 x)).trans (w709980 x)

private lemma w117208 {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, w429849 y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set S := (w707546 y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have w503105 : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := w787505 w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have w945463 : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (w841836 w)).trans_le w503105).ne'
  have w055033 : Function.support (w429849 y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact w833055 (w742971 y) (w962591 hy)
  have w044020 : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ w055033, ← Finset.add_sum_erase S _ w945463]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ w044020, ← logHeight₁_inv y]
    exact w709980 y⁻¹
  rw [← Finset.add_sum_erase S _ w945463] at hsum
  have w220781 : ∑ v ∈ S.erase w, w429849 y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ w962591 hy v
  have hzw : w429849 y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [w429849, hlt, ↓reduceIte]
  linarith

private lemma w855234 {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have w532320 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow w532320 p

private lemma w556068 (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have w731930 : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, w731930] at h
    push_cast
    linarith

private lemma w677685 (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have w731930 : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by
    exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, w731930, ← sub_eq_add_neg] at h
  have hi := w556068 (K := K) i
  linarith

private lemma w215197 (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      w177803 x v + ∑ i ∈ range J, w429849 (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, w429849 (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ w742971 _ v
  split_ifs with h
  · rcases h with h | h
    · have : w177803 x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [w177803, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! w112245
        exact (Finset.one_le_prod w112245).not_gt h
      have h1 : w429849 (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [w429849, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ w429849 (x - (j : K)) v)
        (fun j _ ↦ w742971 (x - (j : K)) v) hi
      have h3 := w528793 x v
      linarith
  · linarith [w528793 x v]

private lemma w872421 (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, w177803 x v + ∑ i ∈ range J, ∑ᶠ v, w429849 (x - i) v := by
  have w713276 : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ w429849 (x - i) v).Finite :=
    fun i hi ↦ w643773 (w713276 i hi)
  have w354291 : (Function.support fun v ↦ ∑ i ∈ range J, w429849 (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v w573381 ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact w573381 (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      w177803 x v + ∑ i ∈ range J, w429849 (x - i) v).Finite :=
    ((w082200 x).union w354291).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ w429849 (x - i) v) hz,
    ← finsum_add_distrib (w082200 x) w354291]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (w833055 (fun v ↦ ?_) (w215197 x J)))
    hG (w215197 x J)
  split_ifs
  exacts [(w841836 v).le, le_rfl]

private lemma w772037 {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, w429849 (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have w713276 : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, w683248, w107972⟩ := hw i hI
    have h1 := w117208 w713276 w w107972
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast w855234 hp w w683248))
    linarith
  · simpa using w008304 w713276

theorem w516390 : w076152 := by
  intro w016332 w659589 s J K _ _ hs x I P hJP hIJ hx hw
  set w196408 : ℤ[X] := ∏ i ∈ range J, (X - C (i : ℤ)) with hQz
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have w428092 : w196408.map (Int.castRingHom ℚ) = Q := by
    simp [hQz, hQ, Polynomial.map_prod]
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have w795580 : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have w487855 : w196408.natDegree = J := by
    rw [← w795580, ← w428092, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hC₀ := w659589 w196408 (w428092 ▸ hsep) (J ^ J) s 0 (w903381 J)
  rw [w428092, w487855] at hC₀
  set C₀ : ℝ := ((w016332 J (J ^ J) s 0 : ℕ) : ℝ) with w042394
  suffices key : (#I : ℝ) * log P / s ≤
      3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + (C₀ + J * J * log 2) by
    have w463900 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have w303204 : (J : ℝ) * J * log 2 ≤ J * J :=
      mul_le_of_le_one_right (by positivity) w463900
    unfold w202822
    push_cast
    linarith
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have w325356 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have w706694 := hC₀ K hs x w325356
  simp only [w795580, Nat.cast_zero, zero_add, div_one] at w706694
  have w886106 := w872421 x J hx
  have w937357 := w114738 x
  have w964944 :
      ∑ i ∈ range J, (∑ᶠ v, w429849 (x - i) v + (if i ∈ I then log P else 0)) ≤
        ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      w772037 (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at w964944
  have w067279 : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (w677685 x i).trans ?_
    have w028466 : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at w067279
  unfold w372658 at w706694
  unfold ht at w706694 ⊢
  rw [hQx, hs] at w706694
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have w178129 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with w513829 | w513829
    · simp [w513829]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast w513829
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right w706694 hd.le
    have w087246 : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have w105579 : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have w358612 : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg w178129 hd.le
  rw [w358612]
  nlinarith

end w387988.w703637
