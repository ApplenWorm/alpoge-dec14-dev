module
public import P.M53808

@[expose] public section

noncomputable section

namespace w439130.w165611

open Module

private theorem w566048 (F : Type) [Field F] [NumberField F] (S : Set F)
    (hS : IntermediateField.adjoin ℚ S = ⊤) :
    ∀ (n : ℕ) (T : Finset F), (T : Set F) ⊆ S →
      finrank (IntermediateField.adjoin ℚ (T : Set F)) F = n →
      ∃ U : Finset F, (U : Set F) ⊆ S ∧ U.card + 1 ≤ T.card + n ∧
        IntermediateField.adjoin ℚ (U : Set F) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hTS hn
    by_cases htop : IntermediateField.adjoin ℚ (T : Set F) = ⊤
    · refine ⟨T, hTS, ?_, htop⟩
      have hpos : 0 < finrank (IntermediateField.adjoin ℚ (T : Set F)) F := finrank_pos
      omega
    · have hnot : ¬ S ⊆ IntermediateField.adjoin ℚ (T : Set F) := by
        intro hsub
        apply htop
        rw [eq_top_iff, ← hS]
        exact IntermediateField.adjoin_le_iff.mpr hsub
      obtain ⟨s, hsS, w941848⟩ := Set.not_subset.mp hnot
      classical
      have hlt : IntermediateField.adjoin ℚ (T : Set F) <
          IntermediateField.adjoin ℚ ((insert s T : Finset F) : Set F) := by
        refine lt_of_le_of_ne (IntermediateField.adjoin.mono _ _ _ ?_) ?_
        · simp
        · intro heq
          apply w941848
          rw [heq]
          exact IntermediateField.subset_adjoin _ _ (by simp)
      have w551031 := IntermediateField.finrank_lt_of_gt (L := F) hlt
      obtain ⟨U, hUS, hcard, hU⟩ := ih _ (hn ▸ w551031) (insert s T)
        (by simpa [Set.insert_subset_iff] using ⟨hsS, hTS⟩) rfl
      refine ⟨U, hUS, ?_, hU⟩
      have := Finset.card_insert_le s T
      omega

theorem w913901 : w773670 := by
  intro F _ _ S hS
  have hbot : finrank (IntermediateField.adjoin ℚ ((∅ : Finset F) : Set F)) F = finrank ℚ F := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot']
  obtain ⟨U, hUS, hcard, hU⟩ := w566048 F S hS _ ∅ (by simp) hbot
  refine ⟨U, hUS, ?_, hU⟩
  rw [Finset.card_empty] at hcard
  omega

end w439130.w165611
