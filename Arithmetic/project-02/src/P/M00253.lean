module
public import P.M31510
public import P.M53298
import P.M44843

@[expose] public section

noncomputable section
namespace w387988.w430892.w782690
open NumberField Height w439130.V IsDedekindDomain

private theorem w913570 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra w713276
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi w713276))

open Classical in
theorem w714941 {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (w110581 : ∀ v, j (a v) ≠ 0)
    (w246939 : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (w490593 : InfinitePlace F → ℝ) (w378146 : ∀ v, 1 ≤ w490593 v)
    (w930635 : ∀ (v : InfinitePlace F) i, v (y i) ≤ w490593 v * v (j (a v)))
    (w702044 : FinitePlace F → ℝ) (w899684 : ∀ w, 1 ≤ w702044 w) (w452133 : (Function.mulSupport w702044).Finite)
    (w594884 : ∀ (w : FinitePlace F) i, w (y i) ≤ w702044 w * w (j (b w))) :
    logHeight y ≤
      w449595 j u a b + ∑ v, (v.mult : ℝ) * Real.log (w490593 v) + ∑ᶠ w, Real.log (w702044 w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, w857782⟩ := w913570 y
  obtain ⟨w074002, w944431⟩ := w913570 j
  obtain ⟨w561525, w828013⟩ := w913570 fun p : B × κ => u p.1 p.2
  set T := T1 ∪ w074002 ∪ w561525 ∪ w452133.toFinset with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have w870312 : ∀ w ∉ T, w ∉ w074002 := fun w hw h => hw (by simp [hT, h])
  have w599381 : ∀ w ∉ T, w ∉ w561525 := fun w hw h => hw (by simp [hT, h])
  have w362027 : ∀ w ∉ T, w702044 w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have w765311 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => w828013 w (w599381 w hw) (b w, t) (hu0 w t)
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
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (w702044 w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (w246939 w)
    have hK : 0 < w702044 w := lt_of_lt_of_le zero_lt_one (w899684 w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (w702044 w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (w042725 w) ?_
      rw [mul_comm]
      exact ciSup_le (w594884 w)
    linarith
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold w449595
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra w738511
      refine hw ?_
      have := w765311 w w738511
      simp only [hc] at this
      simp only [w075502 w w738511, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (w702044 w) = ∑ w ∈ T, Real.log (w702044 w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra w738511
      exact hw (by simp only [w362027 w w738511, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra w738511
      exact hw (w765311 w w738511))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem w313381 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem w925446 (ω : w473788 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.w166049 z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold w473788.w166049
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← w313381, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem w198793 (ω : w473788 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.w166049 z := by
  have w587115 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have w619423 : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [w884877, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have w658292 : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have w923092 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    w658292.subset fun w hw => w619423 (by
      by_contra h
      exact hw (if_neg h))
  have w431907 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    w658292.subset fun w hw => w619423 (by
      by_contra h
      refine hw (if_neg fun w106157 => h (hP w w106157)))
  rw [w925446]
  refine finsum_le_finsum w431907 w923092 fun w => ?_
  by_cases w106157 : P w
  · rw [if_pos w106157, if_pos (hP w w106157)]
  · rw [if_neg w106157]
    split_ifs
    · exact w587115 w
    · exact le_rfl

end w387988.w430892.w782690
