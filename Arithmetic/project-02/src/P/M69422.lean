module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem w547032 :
    ¬HomogeneousIdeal.irrelevant w765699 ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant w765699 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne w765699 (w274989 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal w765699).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def w300292 : ProjectiveSpectrum w765699 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := w547032

private theorem w500523 :
    closure ({w300292} : Set (ProjectiveSpectrum w765699)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem w306866 : IrreducibleSpace w256029 := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := w300292)).closure
  rw [w500523] at h
  exact h

private theorem w201597 (x : w256029) :
    _root_.IsReduced (w256029.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime w765699 x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso w765699 x).hom.hom
    (Proj.stalkIso w765699 x).commRingCatIsoToRingEquiv.injective

theorem w169432 : w435623 := by
  have := w306866
  have : AlgebraicGeometry.IsReduced w256029 :=
    @isReduced_of_isReduced_stalk _ w201597
  exact isIntegral_of_irreducibleSpace_of_isReduced w256029

end w439130.V.w052580
