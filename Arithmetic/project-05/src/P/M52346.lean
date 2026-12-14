module
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height w439130.V

private theorem w913570 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra w713276
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi w713276))

theorem w565298 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (w110581 : ∀ v, j (a v) ≠ 0) (w246939 : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (w490593 : InfinitePlace F → ℝ)
    (w378146 : ∀ v, 1 ≤ w490593 v) (w930635 : ∀ (v : InfinitePlace F) i, v (y i) ≤ w490593 v * v (j (a v)))
    (w702044 : FinitePlace F → ℝ) (w899684 : ∀ w, 1 ≤ w702044 w) (w452133 : (Function.mulSupport w702044).Finite)
    (w594884 : ∀ (w : FinitePlace F) i, w (y i) ≤ w702044 w * w (j (b w))) :
    logHeight y ≤
      w449595 j u a b + ∑ v, (v.mult : ℝ) * Real.log (w490593 v) + ∑ᶠ w, Real.log (w702044 w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, w857782⟩ := w913570 y
  obtain ⟨w074002, w944431⟩ := w913570 j
  set T := T1 ∪ w074002 ∪ w452133.toFinset with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have w870312 : ∀ w ∉ T, w ∉ w074002 := fun w hw h => hw (by simp [hT, h])
  have w599381 : ∀ w ∉ T, w702044 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have w626040 : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have w042725 : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (w490593 v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (w110581 v)
    have hK : 0 < w490593 v := lt_of_lt_of_le zero_lt_one (w378146 v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (w626040 v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (w930635 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (w702044 w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (w246939 w)
    have hK : 0 < w702044 w := lt_of_lt_of_le zero_lt_one (w899684 w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (w042725 w) ?_
    rw [mul_comm]
    exact ciSup_le (w594884 w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [w857782 w (w902941 w hw) i hi]
    · rw [← w857782 w (w902941 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have w075502 : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => w944431 w (w870312 w hw) _ (w246939 w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra w738511
        exact hw (hout w w738511))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (w626040 v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => w042725 w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (w626040 v) _).ne'),
      Real.log_prod (fun w _ => (w042725 w).ne')]
    simp only [Real.log_pow]
  have hS : w449595 j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [w449595, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra w738511
      exact hw (by simp only [w075502 w w738511, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (w702044 w) = ∑ w ∈ T, Real.log (w702044 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra w738511
      exact hw (by simp only [w599381 w w738511, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end w387988.w607049.w782690
