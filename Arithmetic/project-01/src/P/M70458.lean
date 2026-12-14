module
public import P.M80515
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w135282
open Module

public theorem w173441 : w495811 := by
  intro L F _ _ _ _ ι x hx
  have hind := hx.1
  let K := FractionRing (MvPolynomial ι L)
  let E := IntermediateField.adjoin L (Set.range x)
  let e := hind.aevalEquivField
  letI : Algebra (MvPolynomial ι L) E := (e.toRingHom.comp (algebraMap (MvPolynomial ι L) K)).toAlgebra
  letI : Algebra (MvPolynomial ι L) F := ((algebraMap E F).comp (algebraMap (MvPolynomial ι L) E)).toAlgebra
  haveI : IsScalarTower (MvPolynomial ι L) E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAF : ∀ a, algebraMap (MvPolynomial ι L) F a = MvPolynomial.aeval x a :=
    fun a => hind.aevalEquivField_algebraMap_apply_coe a
  haveI : IsScalarTower L (MvPolynomial ι L) F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hAF, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  haveI : IsLocalization (nonZeroDivisors (MvPolynomial ι L)) E :=
    IsLocalization.isLocalization_of_algEquiv (M := nonZeroDivisors (MvPolynomial ι L)) (S := K)
      (P := E) (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl)
  haveI : Algebra.FormallyEtale (MvPolynomial ι L) E :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial ι L))
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : CharZero E := RingHom.charZero (algebraMap E F)
  haveI : Algebra.IsAlgebraic E F := hx.isAlgebraic_field
  haveI : Algebra.IsSeparable E F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  haveI : Algebra.FormallyEtale (MvPolynomial ι L) F := Algebra.FormallyEtale.comp _ E F
  let B : Basis ι F Ω[F⁄L] := (Algebra.TensorProduct.basis F (KaehlerDifferential.mvPolynomialBasis L ι)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L (MvPolynomial ι L) F)
  have hB : ∀ i, B i = KaehlerDifferential.D L F (x i) := by
    intro i
    have h1 : KaehlerDifferential.mvPolynomialBasis L ι i =
        KaehlerDifferential.D L (MvPolynomial ι L) (MvPolynomial.X i) := by
      rw [Basis.apply_eq_iff, KaehlerDifferential.mvPolynomialBasis_repr_D_X]
    have h2 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap L (MvPolynomial ι L) F
      (MvPolynomial.X i)
    rw [hAF, MvPolynomial.aeval_X, LinearEquiv.symm_apply_eq] at h2
    simp only [B, Basis.map_apply, Algebra.TensorProduct.basis_apply, h1]
    exact h2.symm
  have hB' : ⇑B = fun i => KaehlerDifferential.D L F (x i) := funext hB
  exact ⟨hB' ▸ B.linearIndependent, hB' ▸ B.span_eq⟩

end w135282
end w439130.w611278.Dual
