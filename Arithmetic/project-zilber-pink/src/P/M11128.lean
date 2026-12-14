import P.M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 Matrix

namespace w593573

theorem v652981 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem w166443 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • w837720 F s) * w837720 F g = 1 := by
  have hmul : w837720 F s * w837720 F g = (c : F) • 1 := by
    calc w837720 F s * w837720 F g = w837720 F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end w593573

theorem w301862 (zero : w719639) : w593573 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have w102701 := A.dg.w373349 g S hS (w593573.v652981 hc hs)
  have w463900 := mul_le_mul_of_nonneg_left (w748890.w722260 hq) (w322504.w847496 S)
  rw [v542752, v747052.Sub.v751309 (w593573.w166443 hc hs), inf_bot_eq, (zero A).1]
  linarith

end w439130.w906888.v602443.w514021.v262492
