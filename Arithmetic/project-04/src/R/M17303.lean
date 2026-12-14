import Mathlib
import R.M92452
import R.M09175
import R.M27521
import R.M25534

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

theorem w350967 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine w764008 _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem w611029 : w581850.{u} := by
  intro X X' π Z h
  have h1 := h.v243971 Z.support.compl
  rw [w350967 Z] at h1
  exact h1.w468931

end w947660
