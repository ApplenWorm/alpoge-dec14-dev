module
public import P.M08599

noncomputable section
namespace w439130.w611278.Dual.w058998

public theorem w387847 : w736223 := by
  intro L K _ _ _ g m
  haveI := m.isFractionRing
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))
  haveI : Algebra.IsAlgebraic E K := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨t, ht⟩ := m.w045900
  haveI : Finite (t : Set K) := t.finite_toSet.to_subtype
  have fin : FiniteDimensional E (IntermediateField.adjoin E (t : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have top : IntermediateField.adjoin E (t : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have mem : ∀ a : m.ring, (a : K) ∈ IntermediateField.adjoin E (t : Set K) := fun a => by
      have : (a : K) ∈ Algebra.adjoin L (t : Set K) := by
        rw [ht]
        exact a.2
      exact Algebra.adjoin_le (S := ((IntermediateField.adjoin E (t : Set K)).restrictScalars L).toSubalgebra)
        (fun r hr => IntermediateField.subset_adjoin E _ hr) this
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) x
    exact div_mem (mem a) (mem b)
  rw [top] at fin
  exact (IntermediateField.topEquiv : (⊤ : IntermediateField E K) ≃ₐ[E] K).toLinearEquiv.finiteDimensional

end w439130.w611278.Dual.w058998
