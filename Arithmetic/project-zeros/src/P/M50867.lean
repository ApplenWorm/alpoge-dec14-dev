module

public import P.M84343

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w648287
open w357961 w357961.w080701 w883580.Field w004462

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem w370327 {κ : Type} [Fintype κ] (A : κ → w131897 → Prop) :
    v780494 (fun ω => ∃ j, A j ω) ≤ ∑ j, v780494 (A j) := by
  unfold v780494
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end w883580.Field.w648287
