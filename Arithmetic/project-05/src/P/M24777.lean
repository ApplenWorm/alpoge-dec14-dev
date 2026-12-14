module
public import P.M94209

public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem w940113 (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    w681076 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem w061076 (p : MvPolynomial σ K) : 0 ≤ w681076 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem w625254 (p : MvPolynomial σ K) : 0 ≤ w021005 v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem w740605 (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ w021005 v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact w625254 v p

private theorem w626383 (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : w021005 v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem w608056 (μ : σ →₀ ℕ) (c : K) : w681076 v (monomial μ c) = v c := by
  classical
  rw [w940113 v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem w379076 (p p' : MvPolynomial σ K) :
    w681076 v (p + p') ≤ w681076 v p + w681076 v p' := by
  classical
  rw [w940113 v _ support_add, w940113 v p Finset.subset_union_left,
    w940113 v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem w806114 (p p' : MvPolynomial σ K) :
    w681076 v (p * p') ≤ w681076 v p * w681076 v p' := by
  classical
  have w728137 : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have w579418 : w681076 v (0 : MvPolynomial σ K) = 0 := by simp [w681076]
  calc w681076 v (p * p')
      ≤ ∑ α ∈ p.support, w681076 v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [w728137]; exact Finset.le_sum_of_subadditive _ w579418.le (w379076 v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ w579418.le (w379076 v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [w608056, map_mul]
    _ = w681076 v p * w681076 v p' := by rw [w681076, w681076, Finset.sum_mul_sum]

private theorem w204389 (w573381 : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    w021005 v (p * p') ≤ w021005 v p * w021005 v p' := by
  classical
  have hc := mul_nonneg (w625254 v p) (w625254 v p')
  refine w626383 v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ w021005 v p * w021005 v p') ?_ ?_ ?_
  · exact fun a b ha hb => (w573381 a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (w740605 v p _) (w740605 v p' _) (v.nonneg _) (w625254 v p)

private theorem w808849 : w681076 v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, w608056, map_one]

private theorem w752441 : w021005 v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine w626383 v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem w197624 : w190725 := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [w808849], fun _ => by simpa using w752441 v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(w806114 v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (w061076 v _)), fun w573381 => ?_⟩
    exact (w204389 v w573381 _ _).trans (mul_le_mul_of_nonneg_left (ih.2 w573381) (w625254 v _))

end w439130.v861911.w063824
