module
public import P.M77853

noncomputable section

namespace w439130.w611278.w681870.w654008

open IsLocalRing

public theorem w176176 : w746642 := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, w190203, w094685⟩ := h x
  have w000881 : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have w432456 : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [w000881, IsLocalRing.residue_eq_zero_iff]; exact w190203
  have w197245 : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, w000881, IsLocalRing.residue_ne_zero_iff_isUnit]; exact w094685
  have w713276 : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at w197245; exact w197245 rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, w713276, w432456⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) w432456
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => w197245 ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end w439130.w611278.w681870.w654008
