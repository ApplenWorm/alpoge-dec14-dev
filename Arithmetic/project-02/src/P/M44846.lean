import P.M92620

noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888 w439130.w906888.w682013

theorem w685139 : w968291 := by
  intro A ℓ U U'
  have h := A.B.w373948 ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : w837720 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [v747052.Sub.w814341] using h

end w439130.w906888.v602443.w961244
