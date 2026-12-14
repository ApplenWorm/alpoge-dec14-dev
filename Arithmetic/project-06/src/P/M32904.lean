module
public import P.M78551
public import P.M43155
public import P.M29212

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane

theorem w725823 (hL : w207341) : w964972 := by
  intro p _ v τ
  rw [← hL τ]
  have hd := w803799 τ
  have hD : 1728 * w062041 τ = w235363 τ ^ 3 - w325411 τ ^ 2 := by
    rw [w062041]
    ring
  simp only [w709496, w383786]
  constructor
  · field_simp
    linear_combination (w235363 τ ^ 2 * w102959 p v τ ^ 2) * hD
  · field_simp
    linear_combination (w235363 τ ^ 3 * w325411 τ * w102959 p v τ ^ 3) * hD

end w387988.v752461
