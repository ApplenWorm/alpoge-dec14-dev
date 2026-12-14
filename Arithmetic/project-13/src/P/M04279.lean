import P.M64578

noncomputable section
namespace w439130.w906888.w731238
open w357961 w439130.w906888

namespace w730476
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem w108147 (dep : ι → ℕ) (y : ι → v608917 p) (w : G.w536022 dep → A → v608917 p) :
    Matrix.of (G.v099498 dep y w) = w607381 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.v099498, w607381, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem w297209 (dep : ι → ℕ) (y : ι → v608917 p) : w607381 dep y * w607381 dep (-y) = 1 := by
  refine (w108147 dep y (w607381 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.v099498, w607381, Matrix.one_apply, Pi.single_apply, eq_comm]

end w730476

theorem w188319 : w730476 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, w730476.w108147 dep y w⟩
  set N := (w607381 dep y).map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) with hN
  have hinv : N * (w607381 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, w730476.w297209, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end w439130.w906888.w731238
