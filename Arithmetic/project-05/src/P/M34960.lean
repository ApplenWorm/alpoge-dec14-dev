module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w637031 :
    HomogeneousLocalization.Away.mk w765699 (w274989 0) 1 (X 1)
      (by simpa using w274989 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem w370215 : w035599 := by
  intro _ _ h
  apply w637031
  unfold w097255 at h
  have h1 := ((Scheme.germToFunctionField_injective w256029 (w702092 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway w765699 (X 0) (w274989 0) one_pos).inv.hom h1
  simpa using h2

end w439130.V.w052580
