module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
noncomputable def w970226 (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, (p : ℝ)] (by simp [Matrix.det_fin_two, NeZero.ne])

theorem w711882 (p : ℕ) [NeZero p] :
    ((w970226 p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, (p : ℝ)] :=
  rfl

end w387988
