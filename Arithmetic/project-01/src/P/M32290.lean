import P.M95339

namespace w217432.w711555

open NumberField Module IntermediateField

theorem w876194 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k w340002) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] w340002),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : w870640) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] w340002)), f.fieldRange : w870640) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k w340002 = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] w340002)), f.fieldRange by
    simp [normalClosure_def]]

end w217432.w711555
