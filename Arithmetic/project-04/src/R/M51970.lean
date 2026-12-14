import Mathlib
import R.M51935
import R.M81682

universe u

namespace w947660

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem w350359 [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (w316060 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (w316060 f v) :=
    w135671 f v w573381
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (w316060 f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (w316060 f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (w316060 f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem w843605 [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (w316060 f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (w918166 f v w573381 n hn)

theorem w912100
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (w979005 f) (w316060 f v)))) := by
  have : IsLocalization.Away (w687569 f v) (w316060 f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (w687569 f v) ..

instance w147434
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (w979005 f) (w316060 f v)))) :=
  w912100 f v

theorem w906485
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (w979005 f) (w316060 f v)))).base =
      (PrimeSpectrum.basicOpen (w687569 f v) : Set (PrimeSpectrum (w979005 f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := w979005 f)
    (w316060 f v) (w687569 f v)
  exact h

theorem w042850
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (w979005 f) (w316060 f v)))).opensRange =
      PrimeSpectrum.basicOpen (w687569 f v) := by
  apply TopologicalSpace.Opens.ext
  exact w906485 f v

theorem w980094
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (w316060 f v)) =
      (algebraMap (w979005 f) (w316060 f v)).comp
        (algebraMap (MvPolynomial τ R) (w979005 f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (w979005 f) (w316060 f v)

theorem w485441
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (w316060 f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (w979005 f) (w316060 f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (w979005 f))) := by
  rw [w980094 f v, CommRingCat.ofHom_comp, Spec.map_comp]

end w947660
