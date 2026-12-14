module
public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real Height w351061

variable {K : Type*} [Field K]

private lemma w818412 {f : ℤ[X]} {α : K} (hα : aeval α f = 0) :
    (f.leadingCoeff : K) * α ^ f.natDegree =
      -∑ i ∈ range f.natDegree, (f.coeff i : K) * α ^ i := by
  rw [aeval_eq_sum_range, sum_range_succ] at hα
  simp only [zsmul_eq_mul] at hα
  rw [leadingCoeff]
  linear_combination hα

private lemma w799126 (v : AbsoluteValue K ℝ) (n : ℤ) : v (n : K) ≤ |(n : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using v.apply_nat_le_self m
  · simp [v.apply_nat_le_self m]

private lemma w725725 (v : AbsoluteValue K ℝ) {f : ℤ[X]} {α : K}
    (hf : 0 < f.natDegree) (hα : aeval α f = 0) :
    v (f.leadingCoeff : K) * max (v α) 1 ≤
      ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
  have hS : ∑ i ∈ range f.natDegree, |(f.coeff i : ℝ)| ≤
      ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
    rw [sum_range_succ]
    linarith [abs_nonneg (f.coeff f.natDegree : ℝ)]
  have hlc : v (f.leadingCoeff : K) ≤ ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
    refine (w799126 v _).trans ?_
    rw [sum_range_succ, leadingCoeff]
    linarith [sum_nonneg fun i (_ : i ∈ range f.natDegree) ↦ abs_nonneg (f.coeff i : ℝ)]
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hlc
  rw [max_eq_left h.le]
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e + 1 := ⟨f.natDegree - 1, by omega⟩
  have hpos : 0 < v α ^ e := pow_pos (by linarith) e
  have key : v (f.leadingCoeff : K) * v α * v α ^ e ≤
      (∑ i ∈ range f.natDegree, |(f.coeff i : ℝ)|) * v α ^ e := by
    calc v (f.leadingCoeff : K) * v α * v α ^ e
        = v ((f.leadingCoeff : K) * α ^ f.natDegree) := by
          rw [map_mul, map_pow, he, pow_succ]; ring
      _ = v (∑ i ∈ range f.natDegree, (f.coeff i : K) * α ^ i) := by
          rw [w818412 hα, AbsoluteValue.map_neg]
      _ ≤ ∑ i ∈ range f.natDegree, v ((f.coeff i : K) * α ^ i) := v.sum_le _ _
      _ ≤ ∑ i ∈ range f.natDegree, |(f.coeff i : ℝ)| * v α ^ e := by
          refine sum_le_sum fun i hi ↦ ?_
          rw [map_mul, map_pow]
          have hi' : i ≤ e := by rw [mem_range] at hi; omega
          exact mul_le_mul (w799126 v _) (pow_le_pow_right₀ h.le hi')
            (by positivity) (abs_nonneg _)
      _ = (∑ i ∈ range f.natDegree, |(f.coeff i : ℝ)|) * v α ^ e := by rw [sum_mul]
  exact (le_of_mul_le_mul_right key hpos).trans hS

private lemma w721069 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {f : ℤ[X]} {α : K} (hf : 0 < f.natDegree) (hα : aeval α f = 0) :
    v (f.leadingCoeff : K) * max (v α) 1 ≤ 1 := by
  have hint (n : ℤ) : v (n : K) ≤ 1 := w573381.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (fun a ↦ v.map_neg a)
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hint _
  rw [max_eq_left h.le]
  obtain ⟨e, he⟩ : ∃ e, f.natDegree = e + 1 := ⟨f.natDegree - 1, by omega⟩
  have hpos : 0 < v α ^ e := pow_pos (by linarith) e
  have hsum : v (∑ i ∈ range f.natDegree, (f.coeff i : K) * α ^ i) ≤ v α ^ e := by
    refine sum_induction _ (fun x ↦ v x ≤ v α ^ e) (fun a b ha hb ↦ (w573381 a b).trans
      (max_le ha hb)) (by simp [hpos.le]) fun i hi ↦ ?_
    rw [map_mul, map_pow]
    have hi' : i ≤ e := by rw [mem_range] at hi; omega
    calc v (f.coeff i : K) * v α ^ i ≤ 1 * v α ^ e :=
          mul_le_mul (hint _) (pow_le_pow_right₀ h.le hi') (by positivity) zero_le_one
      _ = v α ^ e := one_mul _
  have key : v (f.leadingCoeff : K) * v α * v α ^ e ≤ 1 * v α ^ e := by
    calc v (f.leadingCoeff : K) * v α * v α ^ e
        = v ((f.leadingCoeff : K) * α ^ f.natDegree) := by
          rw [map_mul, map_pow, he, pow_succ]; ring
      _ = v (∑ i ∈ range f.natDegree, (f.coeff i : K) * α ^ i) := by
          rw [w818412 hα, AbsoluteValue.map_neg]
      _ ≤ 1 * v α ^ e := by rw [one_mul]; exact hsum
  exact le_of_mul_le_mul_right key hpos

variable [CharZero K] [AdmissibleAbsValues K]

private lemma w095203 {f : ℤ[X]} {α : K} (hf : f ≠ 0)
    (hα : aeval α f = 0) :
    mulHeight₁ α ≤ (∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)|) ^ totalWeight K := by
  set S := ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)|
  have w795580 : 0 < f.natDegree := by
    by_contra h0
    have w918091 : f.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero w918091, aeval_C, algebraMap_int_eq, eq_intCast,
      Int.cast_eq_zero] at hα
    exact hf (by rw [eq_C_of_natDegree_eq_zero w918091, hα, map_zero])
  have hc : (f.leadingCoeff : K) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr hf
  have hB : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      v.val (f.leadingCoeff : K)).HasFiniteMulSupport :=
    AdmissibleAbsValues.hasFiniteMulSupport hc
  have hD : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      max (v.val α) 1).HasFiniteMulSupport := by
    rcases eq_or_ne α 0 with rfl | hα0
    · simp [Function.HasFiniteMulSupport]
    refine (AdmissibleAbsValues.hasFiniteMulSupport hα0).subset fun v w573381 ↦ ?_
    simp only [Function.mem_mulSupport] at w573381 ⊢
    intro h1
    exact w573381 (by rw [h1, max_self])
  have hBD : (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      v.val (f.leadingCoeff : K) * max (v.val α) 1).HasFiniteMulSupport :=
    (hB.union hD).subset (Function.mulSupport_mul _ _)
  have hfin : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      v.val (f.leadingCoeff : K) * max (v.val α) 1 ≤ 1 := by
    calc ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
          v.val (f.leadingCoeff : K) * max (v.val α) 1
        ≤ ∏ᶠ _ : AdmissibleAbsValues.nonarchAbsVal (K := K), (1 : ℝ) :=
          finprod_le_finprod₀ hBD (fun v ↦ by positivity)
            (by simp [Function.HasFiniteMulSupport]) fun v ↦
            w721069
              (AdmissibleAbsValues.isNonarchimedean v.val v.prop) w795580 hα
      _ = 1 := finprod_one
  have w075085 : ((AdmissibleAbsValues.archAbsVal (K := K)).map
      (fun v ↦ v (f.leadingCoeff : K) * max (v α) 1)).prod ≤
      ((AdmissibleAbsValues.archAbsVal (K := K)).map (fun _ ↦ S)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ by positivity)
      fun v _ ↦ w725725 v w795580 hα
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ abs_nonneg _
  calc mulHeight₁ α
      = ((AdmissibleAbsValues.archAbsVal (K := K)).map (· (f.leadingCoeff : K))).prod *
          (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), v.val (f.leadingCoeff : K)) *
          mulHeight₁ α := by
        rw [AdmissibleAbsValues.product_formula hc, one_mul]
    _ = ((AdmissibleAbsValues.archAbsVal (K := K)).map
          (fun v ↦ v (f.leadingCoeff : K) * max (v α) 1)).prod *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
          v.val (f.leadingCoeff : K) * max (v.val α) 1 := by
        rw [mulHeight₁_eq, Multiset.prod_map_mul, finprod_mul_distrib hB hD]
        ring
    _ ≤ ((AdmissibleAbsValues.archAbsVal (K := K)).map (fun _ ↦ S)).prod * 1 :=
        mul_le_mul w075085 hfin (finprod_nonneg fun v ↦ by positivity)
          (Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact hS)
    _ = S ^ totalWeight K := by
        rw [mul_one, Multiset.map_const', Multiset.prod_replicate, totalWeight]

theorem w587125 : w806681 := by
  intro r A K _ _ α f X hX hf w795580 hcoeff hα
  set S := ∑ i ∈ range (f.natDegree + 1), |(f.coeff i : ℝ)|
  have hn : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hw : totalWeight K = Module.finrank ℚ K := NumberField.totalWeight_eq_finrank K
  have w774704 : ht α ≤ Real.log S := by
    unfold ht
    rw [div_le_iff₀ hn, logHeight₁]
    calc Real.log (mulHeight₁ α) ≤ Real.log (S ^ totalWeight K) :=
          Real.log_le_log (mulHeight₁_pos α) (w095203 hf hα)
      _ = Real.log S * Module.finrank ℚ K := by rw [Real.log_pow, hw]; ring
  have hS1 : (1 : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
    refine h1.trans ?_
    rw [leadingCoeff]
    exact single_le_sum (f := fun i ↦ |(f.coeff i : ℝ)|) (fun i _ ↦ abs_nonneg _)
      (self_mem_range_succ _)
  have w493827 : 0 < X ^ A := pow_pos (by linarith) A
  have w886785 : S ≤ (r + 1) * X ^ A := by
    calc S ≤ ∑ _i ∈ range (f.natDegree + 1), X ^ A := sum_le_sum fun i _ ↦ hcoeff i
      _ = (f.natDegree + 1) * X ^ A := by simp
      _ ≤ (r + 1) * X ^ A := by gcongr
  have w345303 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hr : Real.log ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) * Real.log 2 := by
    have h2 : ((r : ℝ) + 1) ≤ 2 ^ (r + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r + 1)).le
    calc Real.log ((r : ℝ) + 1) ≤ Real.log (2 ^ (r + 1)) := Real.log_le_log (by positivity) h2
      _ = ((r : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  calc ht α ≤ Real.log S := w774704
    _ ≤ Real.log ((r + 1) * X ^ A) := Real.log_le_log (by linarith) w886785
    _ = Real.log ((r : ℝ) + 1) + A * Real.log X := by
        rw [Real.log_mul (by positivity) w493827.ne', Real.log_pow]
    _ ≤ ((r : ℝ) + 1) * Real.log X + A * Real.log X := by
        have := mul_le_mul_of_nonneg_left w345303 (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
        linarith
    _ = (w945748 r A : ℝ) * Real.log X := by
        simp only [w945748]; push_cast; ring

end w387988.w703637
