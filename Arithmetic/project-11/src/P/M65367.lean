import P.M65210

open scoped NNReal
namespace w403962.w895625

variable [v074912]

theorem w084428 : w414963 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ v074912.sz k := by have := v074912.w641148 k; omega
  have hM : ∀ m : ι, w523261 x m ≤ 1 := fun m => by
    unfold w523261
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show w629505 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end w403962.w895625
