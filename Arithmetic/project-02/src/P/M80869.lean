module
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w430892.w793169
open NumberField w439130.V

private theorem w913570 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra w713276
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi w713276))

open Classical in
private theorem w680999 {F B κ : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    (j : B → F) (u : B → κ → F) (b : FinitePlace F → B) (hu : ∀ β t, u β t ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)).Finite := by
  obtain ⟨w074002, w944431⟩ := w913570 j
  obtain ⟨w561525, w828013⟩ := w913570 fun p : B × κ => u p.1 p.2
  refine (w074002 ∪ w561525).finite_toSet.subset fun w hw => ?_
  by_contra w738511
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at w738511
  apply hw
  show Real.log (w (j (b w))) - _ = 0
  have hc : ¬ ∃ t, w (u (b w) t) ≠ 1 := by
    push_neg
    exact fun t => w828013 w w738511.2 (b w, t) (hu _ t)
  rw [if_neg hc, sub_zero]
  by_cases hj : j (b w) = 0
  · rw [hj, map_zero, Real.log_zero]
  · rw [w944431 w w738511.1 _ hj, Real.log_one]

open Classical in
theorem w167799 {F B B' κ κ' : Type} [Field F] [NumberField F] [Finite B] [Finite B']
    [Finite κ] [Finite κ'] (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (j' : B' → F) (u' : B' → κ' → F) (a' : InfinitePlace F → B') (b' : FinitePlace F → B')
    (hu : ∀ β t, u β t ≠ 0) (hu' : ∀ β t, u' β t ≠ 0)
    (w490593 : InfinitePlace F → ℝ) (w702044 : FinitePlace F → ℝ) (w594884 : (Function.support w702044).Finite)
    (P : FinitePlace F → Prop) (hP : {w | P w}.Finite)
    (hinf : ∀ v, Real.log (v (j (a v))) ≤ w490593 v + Real.log (v (j' (a' v))))
    (hfin : ∀ w, Real.log (w (j (b w))) -
        (if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      w702044 w + (Real.log (w (j' (b' w))) -
        (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
        (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) :
    w449595 j u a b ≤ w449595 j' u' a' b' + ∑ v, (v.mult : ℝ) * w490593 v + ∑ᶠ w, w702044 w +
      ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hf := w680999 j u b hu
  have hg := w680999 j' u' b' hu'
  have hPs : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hP.subset fun w hw => by
      by_contra h
      exact hw (if_neg h)
  have w287891 : (Function.support fun w : FinitePlace F => w702044 w + (Real.log (w (j' (b' w))) -
      (if ∃ t, w (u' (b' w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))).Finite :=
    (w594884.union hg).subset (Function.support_add _ _)
  have hsum := finsum_le_finsum hf ((w287891.union hPs).subset (Function.support_add _ _)) hfin
  rw [finsum_add_distrib w287891 hPs, finsum_add_distrib w594884 hg] at hsum
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (a' v))) + ∑ v, (v.mult : ℝ) * w490593 v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, add_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  unfold w449595
  linarith

end w387988.w430892.w793169
