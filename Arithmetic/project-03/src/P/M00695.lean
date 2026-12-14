module
public import P.M19380

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w331952
open MvPolynomial w439130.V.w618655 NumberField Height Module

private lemma w566132 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma w388385 {σ K : Type*} [Field K] (v : AbsoluteValue K ℝ) (P Q : MvPolynomial σ K) :
    ∑ t ∈ (P + Q).support, v ((P + Q).coeff t) ≤
      ∑ t ∈ P.support, v (P.coeff t) + ∑ t ∈ Q.support, v (Q.coeff t) := by
  classical
  have h1 : ∑ t ∈ (P + Q).support, v ((P + Q).coeff t) = ∑ t ∈ P.support ∪ Q.support, v ((P + Q).coeff t) :=
    Finset.sum_subset support_add fun t _ ht => by rw [notMem_support_iff.mp ht, v.map_zero]
  have h2 : ∑ t ∈ P.support, v (P.coeff t) = ∑ t ∈ P.support ∪ Q.support, v (P.coeff t) :=
    Finset.sum_subset Finset.subset_union_left fun t _ ht => by rw [notMem_support_iff.mp ht, v.map_zero]
  have h3 : ∑ t ∈ Q.support, v (Q.coeff t) = ∑ t ∈ P.support ∪ Q.support, v (Q.coeff t) :=
    Finset.sum_subset Finset.subset_union_right fun t _ ht => by rw [notMem_support_iff.mp ht, v.map_zero]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

private lemma w880422 {α σ K : Type*} [Field K] (v : AbsoluteValue K ℝ) (s : Finset α)
    (f : α → MvPolynomial σ K) : ∑ t ∈ (∑ a ∈ s, f a).support, v ((∑ a ∈ s, f a).coeff t) ≤
      ∑ a ∈ s, ∑ t ∈ (f a).support, v ((f a).coeff t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := w388385 v (f a) (∑ b ∈ s, f b)
    linarith

private lemma w730601 {σ K : Type*} [Field K] (v : AbsoluteValue K ℝ) (d : σ →₀ ℕ) (a : K) :
    ∑ t ∈ (monomial d a).support, v ((monomial d a).coeff t) = v a := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [support_monomial, if_neg ha, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private lemma w315146 {α σ K : Type*} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    (s : Finset α) (f : α → MvPolynomial σ K) (t : σ →₀ ℕ) (h : ∀ a ∈ s, v ((f a).coeff t) ≤ 1) :
    v ((∑ a ∈ s, f a).coeff t) ≤ 1 := by
  classical
  rw [coeff_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

public theorem w160986 : w124369 := by
  intro K _ _ ι κ _ _ s m ζ x R hm hζ hR
  have hx0 := logHeight_nonneg x
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) = 0 := funext fun q => isEmptyElim q
    rw [this, logHeight_zero]
    positivity
  set p : κ → MvPolynomial ι K := fun q => ∑ d ∈ (R q).support,
    monomial (Finsupp.some d) (((R q).coeff d : K) * ζ ^ d none) with hp
  have w107972 : ∀ q, (p q).eval x = aeval (fun o : Option ι => o.elim ζ x) (R q) := by
    intro q
    conv_rhs => rw [(R q).as_sum]
    rw [hp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial, aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    simp only [Option.elim, algebraMap_int_eq, eq_intCast]
    ring
  have hhom : ∀ q, (p q).IsHomogeneous 3 := by
    intro q
    refine IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ ?_
    have hw := (hR q).2 (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_option_index d
      (fun (o : Option ι) (c : ℕ) => c • (o.elim 0 fun _ => 1 : ℕ)) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)] at hw
    change ∑ i ∈ d.some.support, d.some i = 3
    simpa [Finsupp.sum, Finsupp.some_apply] using hw
  have w663548 : ∀ v : AbsoluteValue K ℝ, v ζ = 1 := fun v =>
    (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hm.ne').mp (by rw [← v.map_pow, hζ, v.map_one])
  have hB : mulHeightBound p ≤ (2 ^ s : ℝ) ^ totalWeight K := by
    classical
    have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
        ⨆ j, max (⨆ t : (p j).support, v.val ((p j).coeff t)) 1 = 1 := by
      refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun t ↦ ?_) zero_le_one).trans ciSup_const
      have w573381 := AdmissibleAbsValues.isNonarchimedean _ v.prop
      refine w315146 w573381 _ _ _ fun d _ => ?_
      rw [coeff_monomial]
      split_ifs
      · rw [v.val.map_mul, v.val.map_pow, w663548, one_pow, mul_one]
        simpa using w573381.apply_intCast_le_one (by simp) v.val.map_one v.val.map_neg (n := (R j).coeff d)
      · rw [v.val.map_zero]
        exact zero_le_one
    rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (2 ^ s : ℝ)).prod := by
          refine Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
            fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
          change ∑ t ∈ (p j).support, v ((p j).coeff t) ≤ _
          refine (w880422 v _ _).trans ?_
          simp only [w730601]
          calc ∑ d ∈ (R j).support, v (((R j).coeff d : K) * ζ ^ d none) ≤
                ∑ d ∈ (R j).support, (((R j).coeff d).natAbs : ℝ) :=
                Finset.sum_le_sum fun d _ => by
                  rw [v.map_mul, v.map_pow, w663548, one_pow, mul_one]
                  exact w566132 v _
            _ ≤ 2 ^ s := by exact_mod_cast (hR j).1.2
      _ = _ := by simp [totalWeight]
  have he := logHeight_eval_le hhom x
  have w990265 : (fun j => (p j).eval x) = fun q => aeval (fun o : Option ι => o.elim ζ x) (R q) := funext w107972
  rw [w990265] at he
  have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hw : (totalWeight K : ℝ) = finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have w463900 : Real.log (max (mulHeightBound p) 1) ≤ s * finrank ℚ K := by
    have h2 : Real.log ((2 ^ s : ℝ) ^ totalWeight K) = totalWeight K * (s * Real.log 2) := by
      rw [Real.log_pow, Real.log_pow]
    calc _ ≤ Real.log ((2 ^ s : ℝ) ^ totalWeight K) :=
          Real.log_le_log (by positivity) (max_le hB (one_le_pow₀ (one_le_pow₀ one_le_two)))
      _ = totalWeight K * (s * Real.log 2) := h2
      _ ≤ totalWeight K * (s * 1) := by gcongr
      _ = s * finrank ℚ K := by rw [hw]; ring
  push_cast at he
  linarith

end w439130.w611278.w960669.w331952
