import Mathlib
import R.M51935

universe u

namespace w947660

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev w687569 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    w979005 f :=
  w388396 f (w265411 f v).det

abbrev w316060 [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (w687569 f v)

theorem w579177 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (w979005 f) (w316060 f v) (w687569 f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (w687569 f v)) (w316060 f v)
    ⟨w687569 f v, Submonoid.mem_powers _⟩

theorem w153230 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    IsUnit (algebraMap (w979005 f) (w316060 f v)
      (w516052 f v w573381).jacobian) := by
  rw [w361735, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (w579177 f v)

private def w470510 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (w979005 f) (w316060 f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := w316060 f v) (r := w687569 f v)

private def w464822 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (w316060 f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (w470510 f v).toPreSubmersivePresentation
    (w516052 f v w573381)

private theorem w989570 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    IsUnit (w464822 f v w573381).jacobian := by
  rw [w464822,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (w153230 f v w573381).mul (w470510 f v).jacobian_isUnit

private def w506548 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (w316060 f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := w464822 f v w573381
      jacobian_isUnit := w989570 f v w573381 }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem w135671 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (w316060 f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨w506548 f v w573381⟩⟩

theorem w287977 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (w316060 f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    w506548 f v w573381, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem w272631 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (w316060 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (w316060 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (w316060 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (w316060 f v)))
  rw [h]
  exact w135671 f v w573381

theorem w918166
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (w573381 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (w316060 f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (w316060 f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (w316060 f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (w316060 f v)))
  rw [h]
  exact w287977 f v w573381 n hn

end

end w947660
