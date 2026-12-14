module
public import P.M64764

@[expose] public section

noncomputable section

namespace w439130.w250134

open w351061

theorem w614404 (F : Type) [Field F] [NumberField F] (n : ℕ) (B : ℝ) :
    {G : MvPolynomial (Fin 2) F | G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B}.Finite := by
  classical
  set c : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n with hc
  set M : Set (Fin 2 →₀ ℕ) := Set.Iic c
  have : Finite M := (Set.finite_Iic c).to_subtype
  have hS : {x : F | ht x ≤ B}.Finite := by
    refine (NumberField.finite_setOfPred_logHeight₁_le F (B * Module.finrank ℚ F)).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rwa [ht, div_le_iff₀ w106695] at hx
  have hsupp : ∀ G : MvPolynomial (Fin 2) F, G.totalDegree ≤ n → ∀ m ∈ G.support, m ∈ M := by
    intro G hG m hm
    refine Finsupp.le_def.2 fun i => ?_
    simpa [hc] using ((MvPolynomial.monomial_le_degreeOf i hm).trans
      (MvPolynomial.degreeOf_le_totalDegree G i)).trans hG
  refine Set.Finite.of_finite_image (f := fun G (m : M) => G.coeff m) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : M => insert (0 : F) {x | ht x ≤ B})
      fun _ => hS.insert 0).subset ?_
    rintro _ ⟨G, ⟨-, hB⟩, rfl⟩ m -
    by_cases hm : (m : Fin 2 →₀ ℕ) ∈ G.support
    · exact Or.inr ((Finset.single_le_sum (fun m _ => w552000 (G.coeff m)) hm).trans hB)
    · exact Or.inl (MvPolynomial.notMem_support_iff.1 hm)
  · intro G₁ h₁ G₂ h₂ he
    ext m
    by_cases hm : m ∈ M
    · exact congrFun he ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h => hm (hsupp _ h₁.1 _ h),
        MvPolynomial.notMem_support_iff.1 fun h => hm (hsupp _ h₂.1 _ h)]

end w439130.w250134
