import P.M96061

noncomputable section

open Polynomial

namespace w439130.w733592.w096420

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w698486 {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : O.valuation ε = 1) (w458937 : IsAlgebraic E ε) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1 := by
  classical
  set P := minpoly E ε
  have hP0 : P ≠ 0 := minpoly.ne_zero w458937.isIntegral
  have hPε : aeval ε P = 0 := minpoly.aeval E ε
  obtain ⟨i0, w802658, hmax⟩ := P.support.exists_max_image (fun i => O.valuation (P.coeff i : L))
    (nonempty_support_iff.mpr hP0)
  set c := P.coeff i0
  have hc : c ≠ 0 := mem_support_iff.mp w802658
  have w916902 : (c : L) ≠ 0 := by exact_mod_cast hc
  have hvc : O.valuation (c : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr w916902
  set a : ℕ → E := fun i => c⁻¹ * P.coeff i with ha
  have w626808 : ∀ i, O.valuation (a i : L) ≤ 1 := by
    intro i
    by_cases hi : i ∈ P.support
    · have h := hmax i hi
      simp only [ha, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hvc), mul_one]
      exact h
    · simp [ha, notMem_support_iff.mp hi]
  have w554303 : a i0 = 1 := inv_mul_cancel₀ hc
  set N := P.natDegree
  set S := (Finset.range (N + 1)).filter (fun j => O.valuation (a j : L) = 1)
  have w725990 : i0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, w554303]
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_mem_supp i0 w802658), by simp⟩
  set d := S.max' ⟨i0, w725990⟩
  have w317364 : d ∈ S := S.max'_mem _
  have w490760 : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp w317364).1)
  have w624778 : O.valuation (a d : L) = 1 := (Finset.mem_filter.mp w317364).2
  have hgt : ∀ j, d < j → O.valuation (a j : L) < 1 := by
    intro j hj
    refine lt_of_le_of_ne (w626808 j) fun h1 => ?_
    by_cases w525050 : j ≤ N
    · have w839087 : j ∈ S := by simp [S, w525050, h1]
      exact absurd (S.le_max'     j w839087) (not_le.mpr hj)
    · have h0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp w525050)
      simp [ha, h0] at h1
  set Q : E[X] := ∑ i ∈ Finset.range (d + 1), monomial i (a i)
  have w894379 : ∀ i, Q.coeff i = if i ≤ d then a i else 0 := by
    intro i
    simp [Q, coeff_monomial]
  refine ⟨Q, fun i => ?_, ?_, ?_⟩
  · rw [w894379]
    split_ifs
    · exact (O.valuation_le_one_iff _).mp (w626808 i)
    · simp
  · have w437290 : a d ≠ 0 := by
      intro h0
      simp [h0] at w624778
    have w795580 : Q.natDegree = d := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun M hM => ?_) ?_
      · rw [w894379]
        simp [not_le.mpr hM]
      · rw [w894379]
        simpa using w437290
    rw [leadingCoeff, w795580, w894379]
    simpa using w624778
  · have hQe : aeval ε Q = ∑ i ∈ Finset.range (d + 1), (a i : L) * ε ^ i := by
      simp [Q, map_sum, aeval_monomial]
    have hsum : ∑ i ∈ Finset.range (N + 1), (a i : L) * ε ^ i = 0 := by
      have h := congrArg (fun y => (c : L)⁻¹ * y) hPε
      simp only [aeval_eq_sum_range, Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ha, Algebra.smul_def, mul_assoc]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ w490760), ← hQe] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow, hε, one_pow, mul_one]
    exact hgt i (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)

end w439130.w733592.w096420
