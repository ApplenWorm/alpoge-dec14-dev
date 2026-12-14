module
public import P.M77983

@[expose] public section

namespace w439130.V.w850248

open MvPolynomial

theorem w207820 : w248227 := by
  intro K _ _ κ ι _ T hT
  let _ : Algebra (MvPolynomial ι κ) K := (aeval T : MvPolynomial ι κ →ₐ[κ] K).toRingHom.toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial ι κ) K p = aeval T p := fun _ => rfl
  have _ : IsScalarTower κ (MvPolynomial ι κ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [w428092, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial ι κ) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have halg : ∀ x : K, IsAlgebraic (MvPolynomial ι κ) x := by
    intro x
    have hS := hT.isAlgebraic
    rw [Algebra.adjoin_range_eq_range_aeval] at hS
    obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
    have hsurj : Function.Surjective (aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict :=
      AlgHom.rangeRestrict_surjective _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => hsurj (p.coeff n))
    refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    have hcomp : (algebraMap (aeval T : MvPolynomial ι κ →ₐ[κ] K).range K).comp
        ((aeval T : MvPolynomial ι κ →ₐ[κ] K).rangeRestrict : MvPolynomial ι κ →+* _) =
        algebraMap (MvPolynomial ι κ) K := rfl
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
    erw [hq]
    rw [← Polynomial.aeval_def, hpx]
  have _ : Algebra.IsAlgebraic (MvPolynomial ι κ) K := ⟨halg⟩
  let _ : Algebra (FractionRing (MvPolynomial ι κ)) K := FractionRing.liftAlgebra (MvPolynomial ι κ) K
  have _ : IsScalarTower (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial ι κ) K
  have _ : CharZero (FractionRing (MvPolynomial ι κ)) := (algebraMap (FractionRing (MvPolynomial ι κ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι κ)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)))
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial ι κ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial ι κ)) K := Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial ι κ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) K
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale κ (MvPolynomial ι κ) K
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis κ ι)
  have w108647 : ∀ j, b j = KaehlerDifferential.D κ K (T j) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, w428092, aeval_X]
  refine ⟨fun i => Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D κ K)),
    fun i x hx => ?_, fun i j => ?_⟩
  · change (b.coord i).compDer (KaehlerDifferential.D κ K) (algebraMap κ K ⟨x, hx⟩) = 0
    exact Derivation.map_algebraMap _ _
  · change b.coord i (KaehlerDifferential.D κ K (T j)) = _
    rw [← w108647, b.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

end w439130.V.w850248
