module
public import P.M15260

@[expose] public section

namespace w387988

open NumberField Polynomial

theorem w722197 {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hf : 0 < f.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (ρ : L),
      aeval ρ f = 0 ∧ IntermediateField.adjoin F ({ρ} : Set L) = ⊤ ∧
        Module.finrank F L ≤ f.natDegree := by
  classical
  have w029106 : f ≠ 0 := by rintro rfl; simp at hf
  have hfu : ¬IsUnit f := fun h => by simp [natDegree_eq_zero_of_isUnit h] at hf
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hfu w029106
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Module.Finite F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective
  have : FiniteDimensional ℚ (AdjoinRoot g) := Module.Finite.trans F (AdjoinRoot g)
  have : NumberField (AdjoinRoot g) := ⟨⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, inferInstance, AdjoinRoot.root g, ?_, ?_, ?_⟩
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hgf
  · exact IntermediateField.adjoin_root_eq_top g
  · rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_le_of_dvd hgf w029106

end w387988
