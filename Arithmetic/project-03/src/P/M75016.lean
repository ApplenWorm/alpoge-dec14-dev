module

public import P.M52356

@[expose] public section

namespace w387988.w623502

open w387988.w295499

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma w398497 {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma w914872 (hTS : T ⊆ S)
    (w706694 : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := w398497 hTS h
  exact w706694 U hUS hU (hT.subset hUT)

private lemma w617745 (hTS : T ⊆ S)
    (w645889 : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := w398497 hTS h
  exact w645889 U hUS hU (hT.subset hUT)

theorem w494135 : w370677 := by
  intro N hN S hS w706694 w645889
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have w828013 : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (w914872 hTS w706694 hc).trans (by norm_num))
    (w617745 hTS w645889)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff w828013
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end w387988.w623502
