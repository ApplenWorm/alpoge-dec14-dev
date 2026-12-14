import P.M02337
set_option autoImplicit false

namespace w341306.w776185
open MvPolynomial

theorem w055533 : w063982 := by
  intro σ R _ _ z h
  let _ : CommRing (Algebra.adjoin ℂ (Set.range z)) := { (inferInstance : Ring (Algebra.adjoin ℂ (Set.range z))) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 (by
      rintro _ ⟨j, rfl⟩
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 (by rintro _ ⟨i, rfl⟩; exact h j i)).symm)).eq }
  exact ⟨(Algebra.adjoin ℂ (Set.range z)).val.comp (aeval fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => congrArg Subtype.val (aeval_X _ i)⟩

end w341306.w776185
