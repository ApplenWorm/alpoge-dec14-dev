import Mathlib
import R.M59081
import R.M73586
import R.M84029
import R.M08729
import R.M20924
import R.M21731
import R.M55689
import R.M10761
import R.M60657
import R.M91866
import R.M27196
import R.M11020
import R.M54429
import R.M70229
import R.M49707
import R.M19442
import R.M87560
import R.M06058
import R.M25903
import R.M01475
import R.M78482
import R.M75610
import R.M48738
import R.M75363
import R.M37177
import R.M20159
import R.M31313
import R.M80076
import R.M57058

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w643185 :
    (w605563 w957296.{u}).w089194 :=
  w486869 w957296

noncomputable abbrev w650186 : w940945.{u} :=
  w567758 w957296 w307343.{u}

theorem w736788 (A : w940945.{u}) (h : w161826.{u} A) :
    w478839.{u} A w307225
      w481134 w648538 := by
  intro k _ _ Y w864074 _ _ _ _ i hi
  exact h k Y w864074
    (w697795 w307225 w481134
      w648538 k Y w864074) i hi

theorem w215126 :
    w315883.w545558 w315883.w889010.{u} w650186.{u} := by
  have h : w315883.w346371.{u} = w315883.w889010.{u} := by
    funext X T
    rw [w315883.w198017]
    rfl
  have h2 := w315883.w926534 w650186.{u}
  rwa [h] at h2

theorem w843951 :
    w161826.{u} w650186.{u} :=
  w315883.w615977 w315883.w266432.{u}
    w957296.{u} w643185 w307343.{u}
    w215126.{u}

theorem w783858 :
    w676762 w650186.{u} :=
  w210577 w650186.{u}
    w843951

theorem w799415 :
    w650310 w650186.{u} w307225
      w481134 w648538 :=
  w544543 w650186.{u} w307225
    w481134 w648538
    (w736788 w650186.{u}
      w843951)
    (w249406 w650186.{u} w307225
      w481134 w648538)
    w957296

theorem w183916 : w969571 w650186.{u} :=
  w827424 w957296 w643185
    w307343
    (w767882 (w605563 w957296) w643185)

noncomputable def w738209 : w364034.{u} :=
  w085903 w650186.{u} w307225
    w481134 w648538 w799415

end w947660
