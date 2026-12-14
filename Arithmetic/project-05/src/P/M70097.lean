module
public import P.M41487

public section

noncomputable section

namespace w387988.w206840

open Height AdmissibleAbsValues Finset Module w351061

private theorem w894566 {R : Type} [CommSemiring R]
    {q : MvPolynomial (Fin 2) R} {n : ℕ} (hq : q.totalDegree ≤ n) :
    #q.support ≤ (n + 1) ^ 2 := by
  calc #q.support ≤ #(range (n + 1) ×ˢ range (n + 1)) := by
        refine card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h := (MvPolynomial.le_totalDegree hm).trans hq
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h
          simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio]
          omega
        · simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (n + 1) ^ 2 := by rw [card_product, card_range, sq]

private theorem w050081 {K : Type} [Field K] [AdmissibleAbsValues K]
    (x : K) : (fun v : nonarchAbsVal (K := K) ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Set.finite_empty.subset fun v w573381 ↦ w573381 (by simp)
  · exact (hasFiniteMulSupport hx).subset fun v w573381 h ↦ w573381 (by simp [h])

private theorem w072861 {K : Type} [Field K] [AdmissibleAbsValues K]
    {ι σ : Type} [Fintype ι] [Nonempty ι] (p : ι → MvPolynomial σ K) {N : ℕ}
    (hN : ∀ j, #(p j).support ≤ N) :
    mulHeightBound p ≤ N ^ totalWeight K *
      ∏ x ∈ univ.sigma fun j ↦ (p j).support, mulHeight₁ ((p x.1).coeff x.2) := by
  classical
  set T := univ.sigma fun j ↦ (p j).support
  set P : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ x ∈ T, max (v ((p x.1).coeff x.2)) 1 with w799076
  have hP (v : AbsoluteValue K ℝ) : 1 ≤ P v := one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hle (v : AbsoluteValue K ℝ) {j : ι} {s : σ →₀ ℕ} (hs : s ∈ (p j).support) :
      v ((p j).coeff s) ≤ P v :=
    (le_max_left _ 1).trans <| by
      have hx : (⟨j, s⟩ : (_ : ι) × (σ →₀ ℕ)) ∈ T := mem_sigma.mpr ⟨mem_univ j, hs⟩
      change _ ≤ ∏ x ∈ T, _
      rw [← mul_prod_erase T _ hx]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun _ _ ↦ le_max_right _ _)
  have w075085 (v : AbsoluteValue K ℝ) :
      ⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c) ≤ N * P v := by
    have := hP v
    refine Real.iSup_le (fun j ↦ ?_) (by positivity)
    calc (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)
        = ∑ s ∈ (p j).support, v ((p j).coeff s) := rfl
      _ ≤ ∑ s ∈ (p j).support, P v := sum_le_sum fun s hs ↦ hle v hs
      _ = #(p j).support * P v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * P v := by gcongr; exact_mod_cast hN j
  have w518826 (v : nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (p j).support, v.val ((p j).coeff s)) 1 ≤ P v.val := by
    have := hP v.val
    exact Real.iSup_le (fun j ↦ max_le (Real.iSup_le (fun s ↦ hle v.val s.prop) (by positivity))
      this) (by positivity)
  have hg : (fun v : nonarchAbsVal (K := K) ↦ P v.val).HasFiniteMulSupport :=
    .prod (fun x ↦ w050081 ((p x.1).coeff x.2)) T
  have hf : (fun v : nonarchAbsVal (K := K) ↦
      ⨆ j, max (⨆ s : (p j).support, v.val ((p j).coeff s)) 1).HasFiniteMulSupport := by
    refine hg.subset fun v w573381 ↦ ?_
    obtain ⟨j⟩ := ‹Nonempty ι›
    have h1 : 1 ≤ ⨆ j, max (⨆ s : (p j).support, v.val ((p j).coeff s)) 1 :=
      Finite.le_ciSup_of_le j (le_max_right _ _)
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm w573381)) (w518826 v))
  calc mulHeightBound p
      ≤ (archAbsVal.map fun v ↦ N * P v).prod * ∏ᶠ v : nonarchAbsVal (K := K), P v.val := by
        rw [mulHeightBound_eq]
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun j ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
            fun v _ ↦ w075085 v
        · exact finprod_le_finprod₀ hf
            (fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one) hg w518826
        · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ le_max_of_le_right zero_le_one
        · exact Multiset.prod_map_nonneg fun v _ ↦ by have := hP v; positivity
    _ = N ^ totalWeight K * ∏ x ∈ T, mulHeight₁ ((p x.1).coeff x.2) := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc,
          w799076, Multiset.prod_map_prod, finprod_prod_comm _ _ fun x _ ↦
            w050081 ((p x.1).coeff x.2), ← prod_mul_distrib]
        simp only [mulHeight₁_eq]
        rfl

theorem w913994 : w957452 := by
  intro F _ _ ι _ p n b hb w795580 hcoeff
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [show p = 0 from Subsingleton.elim _ _, max_mulHeightBound_zero_one_eq_one, Real.log_one]
    positivity
  set T := univ.sigma fun j ↦ (p j).support
  set N : ℕ := (n + 1) ^ 2
  have hT : (#T : ℝ) ≤ Fintype.card ι * N := by
    rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun j _ ↦ mod_cast w894566 (w795580 j)
  have hH : 1 ≤ (N : ℝ) ^ totalWeight F * ∏ x ∈ T, mulHeight₁ ((p x.1).coeff x.2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (mod_cast Nat.one_le_pow _ _ n.succ_pos))
      (one_le_prod₀ fun _ _ ↦ one_le_mulHeight₁ _)
  have w463900 : ∀ x ∈ T, logHeight₁ ((p x.1).coeff x.2) = finrank ℚ F * ht ((p x.1).coeff x.2) :=
    fun x _ ↦ by rw [ht, mul_div_cancel₀ _ hd.ne']
  calc Real.log (max (mulHeightBound p) 1)
      ≤ Real.log ((N : ℝ) ^ totalWeight F * ∏ x ∈ T, mulHeight₁ ((p x.1).coeff x.2)) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) (max_le (w072861 p
          fun j ↦ w894566 (w795580 j)) hH)
    _ = finrank ℚ F * Real.log N + ∑ x ∈ T, finrank ℚ F * ht ((p x.1).coeff x.2) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          NumberField.totalWeight_eq_finrank, Real.log_prod fun _ _ ↦ (mulHeight₁_pos _).ne',
          ← sum_congr rfl w463900]
        rfl
    _ ≤ finrank ℚ F * N + ∑ _x ∈ T, finrank ℚ F * b := by
        gcongr with x
        · exact Real.log_le_self (Nat.cast_nonneg _)
        · exact hcoeff _ _
    _ = finrank ℚ F * (N + #T * b) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b)) := by
        have := mul_le_mul_of_nonneg_right hT hb
        gcongr
        push_cast [N] at this ⊢
        linarith

end w387988.w206840
