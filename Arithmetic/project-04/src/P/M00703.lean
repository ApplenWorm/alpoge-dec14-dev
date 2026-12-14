module
public import P.M25666
public import P.M83996

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem w009831 (hF : w513139) (τ : ℍ) : w062041 τ ≠ 0 := by
  have h : w062041 τ = w027482 (w177084 τ) := by
    simp only [w062041, w235363, w325411, w027482]
    ring
  rw [h]
  exact (w744110 hF (w177084 τ)).1

end w387988
