module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma w875531 :
    Function.Bijective (algebraMap ℚ (w765699 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem w891726 : w032384 := by
  have : Algebra.FiniteType (w765699 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (w765699 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 w875531
  unfold w032384 w746685
  infer_instance

end w439130.V.w052580
