import P.M39647
import P.M53518

set_option autoImplicit false
namespace w258468
theorem w119720 (h : w439130.w772194.v795747.w941595) : w546095 := by
  rintro k K _ _ _ _ n s tb ⟨T, hT⟩
  classical
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ T.erase 0) := ⟨_, ⟨(T.erase 0).equivFin.symm⟩⟩
  obtain ⟨Y, hY⟩ := h k K ⟨m, Fin.cons 1 fun i => (e i : K), rfl, Fin.cases one_ne_zero fun i => (Finset.mem_erase.1 (e i).2).1,
    top_le_iff.1 (hT.ge.trans (IntermediateField.adjoin_le_iff.2 fun a ha => by
      by_cases z : a = 0
      · subst z
        exact IntermediateField.zero_mem _
      · exact IntermediateField.subset_adjoin _ _ ⟨(e.symm ⟨a, Finset.mem_erase.2 ⟨z, ha⟩⟩).succ, by simp⟩))⟩
    n 1 0 (fun _ => 1) ⟨s, tb⟩ (fun _ => MvPolynomial.isHomogeneous_one _ _) ⟨0, by simp⟩
  exact ⟨Y.M, Y.x, Y.x_zero, Y.w501751, fun b => ⟨Y.x_ne b, (hY b).1⟩⟩
end w258468
