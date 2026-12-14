module

public import P.M80661
public import P.M12605

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w560950 {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset v642603) (V : Finset v642603) :
    ∃ (g : σ → w328301) (J : σ → Finset v642603), (∀ i ∈ s, w617952 (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, w564648, w513829⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := w070184 (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact w564648 i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases w110581 : j = a
      · exact absurd (hia.trans w110581.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left w110581
        simp only [Function.update_self, Function.update_of_ne w110581]
        exact key j hj'
      · subst w110581
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left w110581
        simp only [Function.update_of_ne hia, Function.update_of_ne w110581]
        exact w513829 i hi' j hj' hij

end w883580
