import P.M54061

open scoped NNReal
namespace w439130.E.w735106
open w439130.w949381

theorem w053833 : w101724 := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ w468242 k := by
    unfold w468242
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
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

end w439130.E.w735106
