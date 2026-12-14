import P.M21912

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w461137
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w497794

theorem w205424 (A : v166225) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.w530411 S') =
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ (S ⊔ S')) (A.B.w199037 ℓ S ⊔ A.B.w199037 ℓ S') := by
  have cast : w837720 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [w585747.w546686, cast, A.B.w789482, v747052.Sub.w182493, v747052.Sub.w182493,
      v747052.Sub.v117787,
    v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.v117787]

theorem w278854 (A : v166225) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.w640768 ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.w546686 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.w530411 S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), w205424]
  rfl

end w497794

theorem w010903 : w497794 := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.w530411 S')
    (v747052.v968609.w530411 h h')
  simpa only [w497794.w278854] using ENNReal.summable_toReal fin

end w439130.w906888.v602443.w461137
