import P.M93538

noncomputable section
namespace w439130.w618655.w497509
open w902588
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)
include L

theorem w795548 (c : k) : w668302 k (algebraMap k K c) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, w027017]
  · have hf : algebraMap k K c ≠ 0 := (map_ne_zero _).mpr hc
    have h := w524193 L hf ∅ (fun P hP => absurd (L.w041664 k K P c hc) hP)
    rw [Finset.sum_empty] at h
    exact_mod_cast h

theorem w976029 (f g : K) : w668302 k (f + g) ≤ w668302 k f + w668302 k g := by
  by_cases hf : f = 0
  · simp [hf, w027017]
  by_cases hg : g = 0
  · simp [hg, w027017]
  by_cases hfg : f + g = 0
  · rw [hfg, w027017]; exact Nat.zero_le _
  let s := (w902588.v964276 k f).support ∪ (w902588.v964276 k g).support ∪
    (w902588.v964276 k (f + g)).support
  have hs1 : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (v728558 L hf h))
  have w344415 : ∀ P : w877358 k K, P.v121985 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (v728558 L hg h))
  have w874173 : ∀ P : w877358 k K, P.v121985 (f + g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (v728558 L hfg h)
  zify
  rw [w524193 L hfg s w874173, w524193 L hf s hs1, w524193 L hg s w344415, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := L.w252861 k K P (min (P.v121985 f) (P.v121985 g)) f g (Or.inr (min_le_left _ _))
    (Or.inr (min_le_right _ _))
  rcases h with h | h
  · exact absurd h hfg
  simp only [max_def, min_def] at h ⊢; split_ifs at h ⊢ <;> omega

theorem w730606 (f g : K) : w668302 k (f * g) ≤ w668302 k f + w668302 k g := by
  by_cases hf : f = 0
  · simp [hf, w027017]
  by_cases hg : g = 0
  · simp [hg, w027017]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  let s := (w902588.v964276 k f).support ∪ (w902588.v964276 k g).support ∪
    (w902588.v964276 k (f * g)).support
  have hs1 : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (v728558 L hf h))
  have w344415 : ∀ P : w877358 k K, P.v121985 g ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (v728558 L hg h))
  have w874173 : ∀ P : w877358 k K, P.v121985 (f * g) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (v728558 L hfg h)
  zify
  rw [w524193 L hfg s w874173, w524193 L hf s hs1, w524193 L hg s w344415, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [L.w633397 k K P f g hf hg]
  simp only [max_def]; split_ifs <;> omega

theorem w172478 (f : K) : w668302 k f⁻¹ = w668302 k f := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]
  let s := (w902588.v964276 k f).support
  have hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h => v728558 L hf h
  have hs' : ∀ P : w877358 k K, P.v121985 f⁻¹ ≠ 0 → P ∈ s := fun P h =>
    hs P (by rw [w926864 L hf] at h; omega)
  zify
  rw [w524193 L (inv_ne_zero hf) s hs', w524193 L hf s hs, ← w489917 L hf s hs]
  exact Finset.sum_congr rfl fun P _ => by rw [w926864 L hf, neg_neg]

theorem w147470 (f : K) (hc : ∀ c, f ≠ algebraMap k K c) :
    w668302 k f = Module.finrank (IntermediateField.adjoin k {f}) K ∧ 0 < w668302 k f := by
  obtain ⟨hfin, h⟩ := L.w438562 k K f hc
  have he : w668302 k f = Module.finrank (IntermediateField.adjoin k {f}) K := by
    unfold w668302; rw [h]; simp
  refine ⟨he, ?_⟩
  rw [he]
  exact Module.finrank_pos

theorem w376462 (f : K) (hf : f ≠ 0) : {P : w877358 k K | P.v494659 1 f}.Finite ∧
    {P : w877358 k K | P.v494659 1 f}.ncard ≤ w668302 k f ∧ {P : w877358 k K | ¬P.v494659 0 f}.Finite ∧
    {P : w877358 k K | ¬P.v494659 0 f}.ncard ≤ w668302 k f := by
  let s := (w902588.v964276 k f).support
  have hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h => v728558 L hf h
  have e1 : {P : w877358 k K | P.v494659 1 f} = ↑(s.filter fun P => 1 ≤ P.v121985 f) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, w877358.v494659]
    constructor
    · rintro (h | h)
      · exact absurd h hf
      exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact Or.inr h
  have e2 : {P : w877358 k K | ¬P.v494659 0 f} = ↑(s.filter fun P => P.v121985 f < 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.coe_filter, w877358.v494659, not_or, not_le]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hs P (by omega), h⟩
    · rintro ⟨_, h⟩; exact ⟨hf, h⟩
  have c1 : (((s.filter fun P => 1 ≤ P.v121985 f).card : ℕ) : ℤ) ≤ w668302 k f := by
    rw [w524193 L hf s hs, ← w489917 L hf s hs]
    calc (((s.filter fun P => 1 ≤ P.v121985 f).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => 1 ≤ P.v121985 f), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => 1 ≤ P.v121985 f), max 0 (P.v121985 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ s, max 0 (P.v121985 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  have c2 : (((s.filter fun P => P.v121985 f < 0).card : ℕ) : ℤ) ≤ w668302 k f := by
    rw [w524193 L hf s hs]
    calc (((s.filter fun P => P.v121985 f < 0).card : ℕ) : ℤ)
        = ∑ P ∈ s.filter (fun P => P.v121985 f < 0), (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ s.filter (fun P => P.v121985 f < 0), max 0 (-P.v121985 f) :=
          Finset.sum_le_sum fun P hP => le_max_of_le_right (by
            have := (Finset.mem_filter.mp hP).2; omega)
      _ ≤ ∑ P ∈ s, max 0 (-P.v121985 f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Finset.finite_toSet _
  · rw [e1, Set.ncard_coe_finset]; exact_mod_cast c1
  · rw [e2]; exact Finset.finite_toSet _
  · rw [e2, Set.ncard_coe_finset]; exact_mod_cast c2

theorem w274227 (f : K) (P : w877358 k K) : (P.v121985 f).natAbs ≤ w668302 k f := by
  by_cases hf : f = 0
  · rw [hf, v511322]; simp
  let s := (w902588.v964276 k f).support
  have hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h => v728558 L hf h
  by_cases h0 : P.v121985 f = 0
  · rw [h0]; simp
  have hP := hs P h0
  have a1 : max 0 (P.v121985 f) ≤ (w668302 k f : ℤ) := by
    rw [w524193 L hf s hs, ← w489917 L hf s hs]
    exact Finset.single_le_sum (f := fun P : w877358 k K => max 0 (P.v121985 f))
      (fun _ _ => le_max_left _ _) hP
  have a2 : max 0 (-P.v121985 f) ≤ (w668302 k f : ℤ) := by
    rw [w524193 L hf s hs]
    exact Finset.single_le_sum (f := fun P : w877358 k K => max 0 (-P.v121985 f))
      (fun _ _ => le_max_left _ _) hP
  have a3 := le_max_right 0 (P.v121985 f)
  have w560602 := le_max_right 0 (-P.v121985 f)
  omega

theorem w570098 (f : K) (e : ℕ) :
    w668302 k f ≤ e ↔ ∃ E : v211053 k K, 0 ≤ E ∧ E.v957260 ≤ e ∧ f ∈ w169090 k E := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => ⟨0, le_rfl, ?_, Submodule.zero_mem _⟩, fun _ => by
      rw [w027017]; exact Nat.zero_le _⟩
    simp [v211053.v957260]
  constructor
  · intro h
    refine ⟨(w902588.v964276 k f).mapRange (fun n => max 0 (-n)) (by simp), ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]; intro P; simp
    · have : v211053.v957260 ((w902588.v964276 k f).mapRange (fun n => max 0 (-n)) (by simp)) =
          (w902588.v964276 k f).w438562 := by
        unfold v211053.v957260 v211053.w438562
        rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
      rw [this, ← w284546]; exact_mod_cast h
    · rw [L.w335429 k K]; intro P
      right
      rw [Finsupp.mapRange_apply, v432712 L hf]
      simp only [max_def]; split_ifs <;> omega
  · rintro ⟨E, hE, hd, hm⟩
    rw [L.w335429 k K] at hm
    have w745764 : ∀ P, 0 ≤ E P := fun P => by simpa using Finsupp.le_def.mp hE P
    let s := (w902588.v964276 k f).support ∪ E.support
    have hs : ∀ P : w877358 k K, P.v121985 f ≠ 0 → P ∈ s := fun P h =>
      Finset.mem_union_left _ (v728558 L hf h)
    have h1 : (w668302 k f : ℤ) ≤ E.v957260 := by
      rw [w524193 L hf s hs, w445574 E s Finset.subset_union_right]
      refine Finset.sum_le_sum fun P _ => ?_
      rcases hm P with h | h
      · exact absurd h hf
      have := w745764 P
      simp only [max_def]; split_ifs <;> omega
    exact_mod_cast h1.trans hd

end w439130.w618655.w497509
