import Mathlib
import R.M69892
import R.M29553
import R.M91027
import R.M32825
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w685972 (T : w933046.{u}) (hV : T.v225906)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData) (m : ℕ) :
    w185976 ((T.v288993 K f).w430183 E').ideal m =
      (w164210 T K f) ⁻¹' w185976 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  exact w770519 T.w011900 (CommRingCat.ofHom f) T.ideal m

end w947660
