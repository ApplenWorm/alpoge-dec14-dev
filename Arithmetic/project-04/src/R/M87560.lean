import Mathlib
import R.M25534
import R.M73586
import R.M49707
import R.M10244
import R.M28420
import R.M17238
import R.M25903
import R.M01475
import R.M28606
import R.M47355

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w901071 : w662383.{u} := by
  repeat intro _
  rename_i h
  exact w090975 h

def w605563 (hres : w818840.{u}) : w696434.{u} where
  w736107 := fun T alg j =>
    w027093.v791119 hres w901071 T alg j
  w899051 := fun T rc => w541438 w137122 T rc
  w196899 := fun T rc => w302673.v746049 w137122 T rc

def w567758 (hres : w818840.{u})
    (w062432 : w603051.{u}) : w940945.{u} :=
  (w605563 hres).w111803 w062432

theorem w827424 (hres : w818840.{u})
    (hB : (w605563 hres).w089194) (w062432 : w603051.{u})
    (w246726 : w690946.{u} (w605563 hres)) :
    w969571 (w567758 hres w062432) :=
  w696434.w620605 (w605563 hres) hB w062432 w246726

end w947660

end
