import P.M55593

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 v747052 v747052.Sub

namespace w163343
variable (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w918867 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (w441061 : A.B.w199037 ℓ (S ⊓ v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) = A.B.w199037 ℓ S ⊓ v663963 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.v132842 ℓ).T.rel ((A.B.w199037 ℓ S).map t) ((A.v132842 ℓ).T.w857491 ϑ ((A.B.w199037 ℓ S).map t)) =
      ENNReal.ofReal (ϑ * w322504.w553964 (S.map (w837720 A.F t))) := by
  have e := w257410.w194706 t (A.B.w087250 ℓ S).1 (w441061 ▸ (A.B.w087250 ℓ _).1) h
  rw [← w441061, (A.B.w087250 ℓ S).2, (A.B.w087250 ℓ _).2, w322504.w361357 (w837720 A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (w322504.w847496 _)) (mul_nonneg h (w322504.w847496 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end w163343

theorem w679781 (w199037 : w848103) : w163343 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : w837720 A.F (q • t) = (q : A.F) • w837720 A.F t := by
    ext
    simp [w837720]
  have hC := (A.v132842 ℓ).T.w944867 t _ (A.B.w087250 ℓ S).1.1
  have e' : (A.B.w199037 ℓ S).map (q • t) = (A.v132842 ℓ).T.w857491 (padicValInt ℓ q) ((A.B.w199037 ℓ S).map t) := by
    rw [← A.B.w282760 ℓ _ hC q hq, Sub.v708928, Matrix.smul_mul, Matrix.one_mul]
  rw [w585747.w546686, e, w583701 (Int.cast_ne_zero.2 hq).isUnit,
    (A.v132842 ℓ).T.rel_add (w605169 q t _) (w199037 A ℓ t S).2.2.2, e',
    w163343.w918867 A ℓ t S (w199037 A ℓ t S).2.2.1 (Nat.cast_nonneg _), w585747.w546686]

end w439130.w906888.v602443.w514021.v262492
