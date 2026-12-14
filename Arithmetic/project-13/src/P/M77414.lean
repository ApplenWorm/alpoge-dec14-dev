import P.M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

theorem w694967 : w403694 := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold v949032
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (w016296.w537913 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => w631431 (z α))).trans ?_
  refine add_le_add ht ((w059237 z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, w017908, w883264, le_refl]
  · exact w790946 (z α) (hQ α)

end w439130.E.v973332
