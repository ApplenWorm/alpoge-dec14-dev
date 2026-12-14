module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def w970992 : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

private noncomputable instance : Field w970992 :=
  inferInstanceAs (Field (FractionRing _))

private noncomputable instance : Algebra (MvPolynomial (Fin 2) ℚ) w970992 :=
  inferInstanceAs (Algebra _ (FractionRing _))

private instance : IsFractionRing (MvPolynomial (Fin 2) ℚ) w970992 :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

private instance : CharZero w970992 :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) w970992)

private instance : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) w970992 :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ w970992), ← RingHom.comp_apply, eq_ratCast]

private instance : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) w970992 :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

private theorem w140618 :
    KaehlerDifferential.D ℚ w970992
      (algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 0)) ≠ 0 := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := w970992
  let b := (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ S L).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2))
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ L (algebraMap S L (X i)) := fun i => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective S L)]
    exact X_ne_zero 0
  intro hD
  have h1 : algebraMap S L (X 1) =
      (algebraMap S L (X 1) / algebraMap S L (X 0)) * algebraMap S L (X 0) :=
    (div_mul_cancel₀ _ h0).symm
  have key : b 1 = (algebraMap S L (X 1) / algebraMap S L (X 0)) • b 0 := by
    rw [hb 1, hb 0, h1, Derivation.leibniz, ← h1, hD, smul_zero, add_zero]
  have := congr_arg (fun v => b.repr v 1) key
  simp at this

private theorem w984801 :
    ∃ ψ : HomogeneousLocalization.Away w765699 (X 0) →+* w970992,
      Function.Injective ψ ∧
      ψ (HomogeneousLocalization.Away.mk w765699 (w274989 0) 1 (X 1)
          (by simpa using w274989 1)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 0) := by
  set S := MvPolynomial (Fin 2) ℚ
  set L := w970992
  have hinj : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have h0 : algebraMap S L (X 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact X_ne_zero 0
  have hunit : ∀ s : Submonoid.powers (X 0 : S), IsUnit (algebraMap S L s) := by
    rintro ⟨_, n, rfl⟩
    rw [isUnit_iff_ne_zero, map_pow]
    exact pow_ne_zero _ h0
  let φ : Localization.Away (X 0 : S) →+* L :=
    IsLocalization.lift (S := Localization.Away (X 0 : S)) hunit
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff (M := Submonoid.powers (X 0 : S))
      (S := Localization.Away (X 0 : S)) (hg := hunit)).mpr fun x y => ?_
    constructor
    · intro h
      rw [← IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit x, h,
        IsLocalization.lift_eq (S := Localization.Away (X 0 : S)) hunit y]
    · intro h
      rw [hinj h]
  refine ⟨φ.comp (algebraMap (HomogeneousLocalization.Away w765699 (X 0))
    (Localization.Away (X 0 : S))), fun a c h => HomogeneousLocalization.val_injective _ (hφ h), ?_⟩
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [mul_div_cancel₀ _ h0]

private theorem w139673 [IsIntegral w256029]
    [Nonempty (w702092 0)] :
    ∃ ι : w256029.functionField →+* w970992,
      ι w097255 =
        algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 1) /
          algebraMap (MvPolynomial (Fin 2) ℚ) w970992 (X 0) := by
  obtain ⟨ψ, hψ, w032352⟩ := w984801
  have hU : IsAffineOpen (w702092 0) :=
    Proj.isAffineOpen_basicOpen w765699 (X 0) (w274989 0) one_pos
  let _ := functionField_isFractionRing_of_isAffineOpen w256029 (w702092 0) hU
  let e := (Proj.basicOpenIsoAway w765699 (X 0) (w274989 0)
    one_pos).commRingCatIsoToRingEquiv
  refine ⟨IsFractionRing.lift (A := Γ(w256029, w702092 0))
    (g := ψ.comp e.symm.toRingHom) (hψ.comp e.symm.injective), ?_⟩
  rw [← w032352]
  change IsFractionRing.lift _ (algebraMap Γ(w256029, w702092 0)
    w256029.functionField (e (HomogeneousLocalization.Away.mk w765699
      (w274989 0) 1 (X 1) (by simpa using w274989 1)))) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  exact congr_arg ψ (e.symm_apply_apply _)

theorem w758414 : w155746 := by
  intro _ _
  let := w278752
  obtain ⟨ι, hι⟩ := w139673
  let : Algebra w256029.functionField w970992 := ι.toAlgebra
  have : IsScalarTower ℚ w256029.functionField w970992 :=
    IsScalarTower.of_algebraMap_eq fun q => DFunLike.congr_fun (RingHom.ext_rat _
      ((algebraMap w256029.functionField w970992).comp
        (algebraMap ℚ w256029.functionField))) q
  intro hD
  apply w140618
  rw [← hι]
  have := KaehlerDifferential.map_D ℚ ℚ w256029.functionField w970992
    w097255
  rw [hD, map_zero] at this
  exact this.symm

end w439130.V.w052580
