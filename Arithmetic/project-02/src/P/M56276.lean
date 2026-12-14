module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private instance w361509 (i : Fin 2) :
    Nontrivial (HomogeneousLocalization.Away w765699 (X i)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
  have hX : (X i : MvPolynomial (Fin 2) ℚ) ≠ 0 := X_ne_zero i
  have hinj := IsLocalization.injective (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  exact zero_ne_one (hinj (by rw [map_zero, map_one]; exact h'))

theorem w819591 : w190710 := by
  intro i
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (HomogeneousLocalization.Away w765699 (X i)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have hp : Proj.awayι w765699 (X i) (w274989 i) one_pos p ∈
      (Proj.awayι w765699 (X i) (w274989 i) one_pos).opensRange := ⟨p, rfl⟩
  rw [Proj.opensRange_awayι] at hp
  exact ⟨⟨_, hp⟩⟩

end w439130.V.w052580
