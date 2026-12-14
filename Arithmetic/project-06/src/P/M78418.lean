module
public import P.M79652

@[expose] public section
namespace w439130.v875870.w098820

theorem w485335 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {τ : Fin n → K} (hτ : IsTranscendenceBasis k τ) (hfg : (⊤ : IntermediateField k K).FG) :
    FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K := by
  classical
  obtain ⟨S, hS⟩ := hfg
  set L := IntermediateField.adjoin k (Set.range τ)
  have : Algebra.IsAlgebraic L K := hτ.isAlgebraic_field
  have htop : IntermediateField.adjoin L (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin L (S : Set K)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin L (S : Set K))
    have hx : x ∈ IntermediateField.adjoin k (S : Set K) := by
      rw [hS]; exact IntermediateField.mem_top
    exact hle hx
  have : FiniteDimensional L (IntermediateField.adjoin L (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end w439130.v875870.w098820
