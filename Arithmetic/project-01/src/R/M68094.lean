import Mathlib
import R.M59081
import R.M43768
import R.M75610
import R.M64756
import R.M48738
import R.M36604
import R.M91582
import R.M75363
import R.M43636
import R.M31313
import R.M64085
import R.M79776
import R.M09003
import R.M79618
import R.M57058
import R.M09417
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w239201 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    w001512 k Y p (w738209 k Y p) := by
  have hiso : w478839 w650186.{u} w307225
      w481134 w648538 :=
    w736788 w650186.{u}
      w843951
  have w627014 : w468459 w650186.{u} w307225
      w481134 w648538 :=
    w889160 w650186.{u} w307225
      w481134 w648538
  have w105267 : w111725 w650186.{u} w307225
      w481134 w648538 w799415 :=
    w502064
  show w001512 k Y p
    (w085903 w650186.{u} w307225
      w481134 w648538 w799415 k Y p)
  exact w075589 w650186.{u} w307225
    w481134 w648538 w799415
    (w987318 w650186.{u}
      w183916 w307225 w481134
      w648538)
    w627014
    (w362132 w650186.{u} w307225
      w481134 w648538)
    w105267
    (w233615 w650186.{u} w307225
      w481134 w648538)
    (w208889 w650186.{u} w307225
      w481134 w648538)
    (w651047 w650186.{u} w307225
      w481134 w648538 hiso w627014
      w799415 w105267)
    (w550495 w650186.{u} w307225
      w481134 w648538)
    (w146634 w650186.{u} w307225
      w481134 w648538)
    (w215934 w650186.{u} w307225
      w481134 w648538)
    w703097 w970243 k Y p

theorem w649273 :
    w193201.{u} :=
  w866611 w650186.{u}
    w307225 w481134 w648538
    w183916
    w783858
    w799415
    w337821
    w239201

theorem w455752 :
    w492660.{u} := by
  obtain ⟨R, hR, _, _⟩ := w649273.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).v387898, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end w947660
