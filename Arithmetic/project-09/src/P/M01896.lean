module
public import P.M43313

public section

namespace w439130.w408040.w064542

open Matrix MvPolynomial

theorem w337315 (hMul : w418265) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (w185053 A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (w185053 B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (w185053 (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem w660250 : w886394 := by
  intro hMul w667505 w851231 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [w667505 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, w851231 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact w337315 hMul A B hA hB

end w439130.w408040.w064542
