import P.M53953

noncomputable section

namespace w439130.v917244.w306963

open NumberField w439130.V

open Classical in
theorem v812981 {F B ι : Type} [Field F] [NumberField F] (size : AbsoluteValue F ℝ → ℝ)
    (w700898 : FinitePlace F → ℝ) (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (hinf : ∀ v : InfinitePlace F, size v.1 ≤ Real.log (v (j (a v))))
    (hfin : ∀ w : FinitePlace F, size w.1 ≤ Real.log (w (j (b w))) -
      (if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + w700898 w)
    (hS : (Function.support fun w : FinitePlace F => size w.1).Finite)
    (hA : (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite)
    (hB : (Function.support w700898).Finite) :
    ∑ v : InfinitePlace F, v.mult * size v.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
      w449595 j u a b + ∑ᶠ w, w700898 w := by
  unfold w449595
  have e1 : ∑ᶠ w : FinitePlace F, size w.1 = ∑ w ∈ (hS.union (hA.union hB)).toFinset, size w.1 :=
    finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
  have e2 : ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
      ∑ w ∈ (hS.union (hA.union hB)).toFinset, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left.trans Set.subset_union_right)
  have w694113 : ∑ᶠ w : FinitePlace F, w700898 w = ∑ w ∈ (hS.union (hA.union hB)).toFinset, w700898 w :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right.trans Set.subset_union_right)
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * size v.1 ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ (hS.union (hA.union hB)).toFinset) => hfin w
  rw [Finset.sum_add_distrib] at h2
  rw [e1, e2, w694113]
  linarith

end w439130.v917244.w306963
