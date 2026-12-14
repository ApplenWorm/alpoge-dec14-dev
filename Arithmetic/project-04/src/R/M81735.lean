import Mathlib
import R.M32521
import R.M88821
import R.M08767
import R.M32081
import R.M56705
import R.M01475
import R.M20159

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w225734 : w155796.{u} := by
  intro k _ X X' q _ τ _ c h
  exact w618615 q τ c h

theorem w449309 (w387345 : w650846.{u}) :
    w783156.{u} := by
  intro k _ n m
  exact ⟨w333429 w387345 k n m, w745427 w387345 k n m⟩

theorem w340308 (w851393 : w940945.{u})
    (hAlg : w969571 w851393) (hw : w676762 w851393) (w387345 : w650846.{u})
    (hcmp : w429462.{u}) :
    (w315263 w851393 hw).w991394 :=
  w052592 w851393 hAlg hw w387345 hcmp
    w225734 (w449309 w387345)

end w947660

end
