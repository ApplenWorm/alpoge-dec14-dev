module
public import P.M40309
import P.M00253
import P.M44843

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open NumberField Height Module MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {F : Type} [Field F] [NumberField F]

theorem w204580 (z : Fin (r + 1) → F) (c : S → F) : logHeight z ≤ logHeight (w335257 z c) := by
  have h : z = w335257 z c ∘ fun l => v382616 S r (l, none) := by
    funext l
    simp [w335257, v821038]
  calc logHeight z = logHeight (w335257 z c ∘ fun l => v382616 S r (l, none)) := congrArg _ h
    _ ≤ logHeight (w335257 z c) := logHeight_comp_le _ _

private theorem w390075 (x : F) :
    ∑ᶠ w : FinitePlace F, (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hpos := w387988.w607049.w618655.v803488.w257126 x
  have hfin : ∑ᶠ w : FinitePlace F,
      (if 1 < w x then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    refine finsum_le_finsum (hpos.subset fun w hw => ?_) hpos fun w => ?_
    · have h1 : 1 < w x := by
        by_contra h
        exact hw (if_neg h)
      exact ne_of_gt (lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _))
    · split_ifs with h
      · exact (w387988.w607049.w618655.v803488.w659212 w h).trans (le_max_right _ _)
      · exact Real.posLog_nonneg
  linarith

private theorem w275518 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : w473788 ρ) (ω' : w473788 ρ') (hΛ : ω'.Λ = w864640 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (w : FinitePlace F)
    (hY : ∀ o, ω'.Λ o = ∅ → ∃ j, w (w335257 z c o) < w (w335257 z c j))
    (hz : ¬ ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) :
    ∃ s, 1 < w (c s) ∨ 1 < w (c s)⁻¹ ∨ 1 < w (1 - c s)⁻¹ := by
  push_neg at hz
  obtain ⟨o, ho, hmax⟩ := hz
  have w827815 : ω'.Λ (v382616 S r (o, none)) = ∅ := by
    rw [hΛ]
    ext j'
    simp [w864640, ho]
  obtain ⟨j, hj⟩ := hY _ w827815
  have w865778 : v821038 c (none : w408743 S) = 1 := rfl
  simp only [w335257, Equiv.symm_apply_apply, w865778, mul_one, map_mul] at hj
  have w573381 : 1 < w (v821038 c ((v382616 S r).symm j).2) := by
    by_contra h
    push_neg at h
    have := mul_le_mul (hmax ((v382616 S r).symm j).1) h (by positivity) (by positivity)
    linarith
  generalize ((v382616 S r).symm j).2 = κ at w573381
  rcases κ with _ | ⟨s, t⟩
  · simp [v821038] at w573381
  refine ⟨s, ?_⟩
  fin_cases t
  · simp [v821038] at w573381
    exact Or.inl w573381
  · simp [v821038] at w573381
    exact Or.inr (Or.inl (by simpa using w573381))
  · simp [v821038] at w573381
    have hle := FinitePlace.add_le w 1 (-c s)
    rw [← sub_eq_add_neg, map_one, map_neg_eq_map] at hle
    rcases lt_max_iff.1 (lt_of_lt_of_le w573381 hle) with h | h
    · exact absurd h (lt_irrefl 1)
    · exact Or.inl h
  · simp [v821038] at w573381
    exact Or.inr (Or.inr (by simpa using w573381))

private theorem w426891 {ι : Type} [Fintype ι] (w207828 w495851 : FinitePlace F → Prop)
    {w492105 : DecidablePred w207828} {w833574 : DecidablePred w495851} (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (w153730 : ∀ w, w495851 w → w207828 w) (w482913 : ∀ w, w207828 w → w495851 w ∨ ∃ i, 1 < w (x i)) {B : ℝ}
    (hB : ∑ i, logHeight₁ (x i) ≤ B) :
    ∑ᶠ w, (if w207828 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ᶠ w, (if w495851 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + B := by
  have hN : ∀ w : FinitePlace F, 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_pos <| by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have w313712 : ∀ i, {w : FinitePlace F | 1 < w (x i)}.Finite := fun i =>
    (FinitePlace.hasFiniteMulSupport (hx i)).subset fun w hw => ne_of_gt hw
  have hH : 0 ≤ ∑ i, logHeight₁ (x i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  by_cases hfin : {w | w495851 w}.Finite
  swap
  · have hinf : (Function.support fun w : FinitePlace F =>
        if w207828 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Infinite := fun h =>
      hfin (h.subset fun w hw => by
        simp only [Function.mem_support]
        rw [if_pos (w153730 w hw)]
        exact (hN w).ne')
    rw [finsum_of_infinite_support hinf]
    exact add_nonneg (finsum_nonneg fun w => ite_nonneg (hN w).le le_rfl) (hH.trans hB)
  have w286934 : ({w | w495851 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}).Finite :=
    hfin.union (Set.finite_iUnion w313712)
  have hsub : ∀ (Q : FinitePlace F → Prop) [DecidablePred Q],
      (∀ w, Q w → w ∈ {w | w495851 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)}) →
      (Function.support fun w => if Q w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ⊆
        w286934.toFinset := by
    intro Q _ hQ w hw
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hw (if_neg fun hq => h (hQ w hq))
  have w492727 : ∀ w, w207828 w → w ∈ {w | w495851 w} ∪ ⋃ i, {w : FinitePlace F | 1 < w (x i)} := fun w hw =>
    (w482913 w hw).elim Or.inl fun ⟨i, hi⟩ => Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
  have hi : ∀ i, ∑ w ∈ w286934.toFinset,
      (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤ logHeight₁ (x i) := by
    intro i
    rw [← finsum_eq_sum_of_support_subset _ (hsub (fun w => 1 < w (x i)) fun w hw => Or.inr (Set.mem_iUnion.2 ⟨i, hw⟩))]
    exact w390075 (x i)
  rw [finsum_eq_sum_of_support_subset _ (hsub w207828 w492727),
    finsum_eq_sum_of_support_subset _ (hsub w495851 fun w hw => Or.inl hw)]
  calc ∑ w ∈ w286934.toFinset, (if w207828 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      ≤ ∑ w ∈ w286934.toFinset, ((if w495851 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hs : 0 ≤ ∑ i, (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
          Finset.sum_nonneg fun i _ => ite_nonneg (hN w).le le_rfl
        have w333658 : 0 ≤ if w495851 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 :=
          ite_nonneg (hN w).le le_rfl
        by_cases hY : w207828 w
        · rw [if_pos hY]
          rcases w482913 w hY with hz | ⟨i, hxi⟩
          · rw [if_pos hz]
            linarith
          · have h1 := Finset.single_le_sum
              (f := fun j => if 1 < w (x j) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
              (fun j _ => ite_nonneg (hN w).le le_rfl) (Finset.mem_univ i)
            simp only [if_pos hxi] at h1
            linarith
        · rw [if_neg hY]
          exact add_nonneg w333658 hs
    _ = ∑ w ∈ w286934.toFinset, (if w495851 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          ∑ i, ∑ w ∈ w286934.toFinset,
            (if 1 < w (x i) then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hi i).trans hB)

theorem w539552 {k : Type} [Field k] {ι ι'' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ρ' : ι'' → MvPolynomial (Fin (dim S r + 1)) k} (ω : w473788 ρ) (ω' : w473788 ρ') (hΛ : ω'.Λ = w864640 ω.Λ)
    (z : Fin (r + 1) → F) (c : S → F) (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) :
    ω'.w166049 (w335257 z c) ≤
      ω.w166049 z + ∑ s, (3 * logHeight₁ (c s) + finrank ℚ F * Real.log 2) := by
  have hc' : ∀ s, 1 - c s ≠ 0 := fun s h => hc1 s (sub_eq_zero.1 h).symm
  have w153730 : ∀ w : FinitePlace F, (∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)) →
      ∀ o, ω'.Λ o = ∅ → ∃ j, w (w335257 z c o) < w (w335257 z c j) := by
    intro w hw o' ho'
    rw [hΛ] at ho'
    have h2 : ((v382616 S r).symm o').2 = none := by
      by_contra h
      have hm : o' ∈ w864640 ω.Λ o' := by simp [w864640, h]
      rw [ho'] at hm
      simp at hm
    have h1 : ω.Λ ((v382616 S r).symm o').1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' : v382616 S r (m, none) ∈ w864640 ω.Λ o' := by simp [w864640, hm, h2]
      rw [ho'] at hm'
      simp at hm'
    obtain ⟨j, hj⟩ := hw _ h1
    refine ⟨v382616 S r (j, none), ?_⟩
    simp only [w335257, Equiv.symm_apply_apply, h2]
    simpa [v821038] using hj
  rw [w782690.w925446 ω', w782690.w925446 ω]
  refine w426891 (fun w => ∀ o, ω'.Λ o = ∅ → ∃ j, w (w335257 z c o) < w (w335257 z c j))
    (fun w => ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j))
    (fun p : S × Fin 3 => ![c p.1, (c p.1)⁻¹, (1 - c p.1)⁻¹] p.2) ?_ w153730 ?_ ?_
  · rintro ⟨s, i⟩
    fin_cases i <;> simp [hc0 s, hc' s]
  · intro w hw
    by_cases hz : ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j)
    · exact Or.inl hz
    · obtain ⟨s, hs⟩ := w275518 ω ω' hΛ z c w hw hz
      right
      rcases hs with h | h | h
      · exact ⟨(s, 0), by simpa using h⟩
      · exact ⟨(s, 1), by simpa using h⟩
      · exact ⟨(s, 2), by simpa using h⟩
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := logHeight₁_sub_le (1 : F) (c s)
    rw [logHeight₁_one, NumberField.totalWeight_eq_finrank] at h1
    simp [Fin.sum_univ_three, logHeight₁_inv]
    linarith

end w387988.w430892.w064250
