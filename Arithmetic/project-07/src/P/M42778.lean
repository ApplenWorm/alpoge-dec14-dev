module
public import P.M09210

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix
open scoped MatrixGroups

theorem w261447 : w801394 := by
  intro p _ ρ g h φ
  funext x
  simp only [w849359, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end w439130.v262029.v131027
