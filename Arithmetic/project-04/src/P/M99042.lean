module
public import P.M91794

@[expose] public section

namespace w387988.w167031

open MvPolynomial

private lemma w493276 {m : ℕ} {K : Type} [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) (p : MvPolynomial (Fin m) ℚ) :
    ψ p ∈ IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) := by
  apply IntermediateField.algebra_adjoin_le_adjoin
  have hp : p ∈ Algebra.adjoin ℚ (Set.range (X : Fin m → MvPolynomial (Fin m) ℚ)) := by
    rw [adjoin_range_X]
    trivial
  rw [show (Set.range fun j => ψ (X j)) = ψ '' Set.range X from Set.range_comp ψ X,
    Algebra.adjoin_image]
  exact ⟨p, hp, rfl⟩

theorem w366368 : w270866 := by
  intro m P K _ _ ψ hψ
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := hψ.2 z
  exact div_mem (w493276 ψ a) (w493276 ψ b)

end w387988.w167031
