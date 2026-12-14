import Mathlib
import R.M17303
import R.M25534
import R.M66304
import R.M29553
import R.M55916
import R.M10459
import R.M81442
import R.M20838
import R.M17816
import R.M17238
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

theorem w450488
    (T : w933046.{u}) (_hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : w718279 π Z)
    (x' : X') (hx' : x' ∉ (w642662 π Z).support)
    (A : T.scheme.IdealSheafData) :
    w900427 (A.comap π) x' = w900427 A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [w319826]
    exact Scheme.IdealSheafData.w987728.mpr hc
  have : IsIso (π.stalkMap x') := w851411 π Z hπ x' hx
  exact w829827 π A x'

end w947660
