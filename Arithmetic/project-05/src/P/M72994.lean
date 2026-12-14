import P.M39848

open scoped NNReal
namespace w439130.w949381.v686540
open w439130.E w439130.E.w735106

variable [v074912]

theorem w053833 : w101724 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ v074912.sz k := by have := v074912.w641148 k; omega
  have hM : ∀ m : ι, w754010 x m ≤ 1 := fun m => by
    unfold w754010
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show w029735 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end w439130.w949381.v686540
