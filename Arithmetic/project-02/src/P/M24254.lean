import P.M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 v747052 v747052.Sub

theorem w692464 (w199037 : w848103) : w807862 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : w837720 A.F s * w837720 A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - w837720 A.F t * w837720 A.F s = w837720 A.F (1 - t * s) := by
    ext i j
    simp [w837720, Matrix.mul_apply, Matrix.one_apply]
  have w102701 : S.map (w837720 A.F t) = (⊤ ⊓ S.v663963 (w837720 A.F s)) ⊓ Sub.v663963 (w837720 A.F (1 - t * s)) ⊥ := by
    rw [w677185 hc, top_inf_eq, inf_comm, e]
  have w640775 : A.B.w199037 ℓ (S.map (w837720 A.F t)) ≤ (A.B.w199037 ℓ S).map t := by
    rw [w102701, (w199037 A ℓ (1 - t * s) _).2.2.1, A.B.w373948, w677185 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.v132842 ℓ).T.w644840 w640775

end w439130.w906888.v602443.w514021.v262492
