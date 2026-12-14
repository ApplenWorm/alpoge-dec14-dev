module
public import P.M74365

@[expose] public section

namespace w387988.w304991

private lemma w844021 {α : Type*} {s : Set α} (B : ℝ)
    (h : ∀ t : Finset α, (t : Set α) ⊆ s → (t.card : ℝ) ≤ B) : s.Finite := by
  by_contra hs
  obtain ⟨t, w082701, htc⟩ := Set.Infinite.exists_subset_card_eq hs (⌈B⌉₊ + 1)
  have hB := h t w082701
  rw [htc] at hB
  push_cast at hB
  linarith [Nat.le_ceil B]

theorem w573445 : w153547 := by
  intro C w064394 w512655 w674138 w094007 σ hσ n X hX
  set P : Set (ℤ × ℤ) := {q | w102580 q.1 q.2 ∧ 0 < σ * w160820 q.1 q.2 ∧
    ((σ * w160820 q.1 q.2 : ℤ) : ℝ) ≤ X}
  set T₁ : Set (ℤ × ℤ) := {q | q ∈ w866074 σ X (X ^ 2) ∧ w102580 q.1 q.2}
  set T₂ : Set (ℤ × ℤ) := {q | q ∈ P ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)}
  have hT₁ : T₁.Finite := (w674138 σ X (X ^ 2)).subset fun q hq => hq.1
  have hbound : ∀ t : Finset (ℤ × ℤ), (t : Set (ℤ × ℤ)) ⊆ T₂ →
      (t.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := fun t ht =>
    w094007 σ hσ n X hX t fun q hq => ⟨(ht hq).1.1, (ht hq).1.2.1, (ht hq).1.2.2, (ht hq).2⟩
  have hT₂ : T₂.Finite := w844021 _ hbound
  have hsplit : P = T₁ ∪ T₂ := by
    ext q
    simp only [P, T₁, T₂, w866074, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w418967, hpos, hle⟩
      rcases le_or_gt ((|q.1| ^ 3 : ℤ) : ℝ) (X ^ 2) with h | h
      · exact Or.inl ⟨⟨hpos, hle, h⟩, w418967⟩
      · exact Or.inr ⟨⟨w418967, hpos, hle⟩, h⟩
    · rintro (⟨⟨hpos, hle, -⟩, w418967⟩ | ⟨hP, -⟩)
      · exact ⟨w418967, hpos, hle⟩
      · exact hP
  have hdisj : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun q h₁ h₂ => (not_lt.mpr h₁.1.2.2) h₂.2
  have hP : P.Finite := hsplit ▸ hT₁.union hT₂
  refine ⟨hP.toFinset, fun q => hP.mem_toFinset, ?_⟩
  have hcard : (hP.toFinset.card : ℝ) = T₁.ncard + T₂.ncard := by
    rw [← Set.ncard_eq_toFinset_card P hP, hsplit, Set.ncard_union_eq hdisj hT₁ hT₂]
    push_cast
    rfl
  have w340433 : (T₂.ncard : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
    rw [Set.ncard_eq_toFinset_card T₂ hT₂]
    exact hbound _ (by simp)
  have hc : w521684 σ ≤ 1 := (w512655 σ hσ).2.2.1
  have w462571 : X ^ ((2 : ℝ) / 3) ≤ X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right (by positivity))
  have w238426 : 0 ≤ X ^ ((2 : ℝ) / 3) := by positivity
  have hreg := w064394 σ hσ X hX
  rw [hcard, w733990]
  push_cast
  calc |(T₁.ncard : ℝ) + T₂.ncard - w521684 σ / w674272 * X ^ ((5 : ℝ) / 6)|
      ≤ |(T₁.ncard : ℝ) - w521684 σ / w674272 * X ^ ((5 : ℝ) / 6)| + T₂.ncard := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [Nat.abs_cast]
    _ ≤ (512 * w521684 σ + 20) * X ^ ((2 : ℝ) / 3) +
        C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := add_le_add hreg w340433
    _ ≤ (1044 + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
        nlinarith

end w387988.w304991
