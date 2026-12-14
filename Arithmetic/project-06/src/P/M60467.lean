import P.M92620

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961

namespace w738644

theorem w307412 {T : v556251} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.w899563 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.w899563 Y W,
    sup_comm X W, T.w513545 (le_sup_right : W ≤ Y ⊔ W) X]

end w738644

theorem w194071 : w738644 := by
  intro A ℓ a U U' ha
  have hY : A.B.w199037 ℓ (U ⊓ U') ≤ A.B.w199037 ℓ U := (A.B.w199037 ℓ).mono inf_le_left
  have hY' : A.B.w199037 ℓ (U ⊓ U') ≤ A.B.w199037 ℓ U' := (A.B.w199037 ℓ).mono inf_le_right
  have split := w738644.w307412 hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o)
  rw [A.B.w455992 ℓ a U ha, A.B.w455992 ℓ a _ ha] at split
  have finite : (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U)
      (A.B.w199037 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (w322504.w847496 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (w322504.w847496 _))] at real
  calc A.B.w928336 ℓ a U U'
      ≤ ((A.v132842 ℓ).T.rel (A.B.w199037 ℓ U)
          (A.B.w199037 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.v132842 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.v132842 ℓ).T.w895721 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * w919496.rel U U' := by
        rw [w919496.rel, w322504.w230914, w322504.w230914, mul_sub]
        linarith

end w439130.w906888.v602443.w961244
