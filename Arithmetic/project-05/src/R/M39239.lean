import Mathlib
import R.M30114
import R.M97060
import R.M93428
import R.M88821
import R.M21731
import R.M01475
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w852030 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
    (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → w059955 q []

theorem w409979 : w852030.{u} := by
  intro k _ _ A q hq
  have : AlgebraicGeometry.Smooth q := hq
  exact w215506 q

theorem w521582 (A : w940945.{u}) (h : w676762 A) :
    (w315263 A h).w246880 := by
  intro k _ _ Y p _ _ _ _ D i hi
  have hi' : i < ((D.w386473 A).w344573 (h k Y p D)).w284677.length := hi
  exact w129261.w604245 _ hi'

theorem w052861 (A : w940945.{u}) (h : w676762 A)
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (hw : w650310 A w246726 w937731 w387345) :
    (w315263 A h).w428356 (w238539 w246726 w937731 w387345) =
      w085903 A w246726 w937731 w387345 hw := by
  funext k _ _ Y p _ _ _ _
  rw [w874185.w822798, w432939]
  exact w779746 A h w246726 w937731 w387345 hw k Y p

end w947660

end
