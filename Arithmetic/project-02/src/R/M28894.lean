import Mathlib
import R.M66343
import R.M86067
import R.M91027
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w933046

theorem w964978 (T : w933046.{u}) (hV : T.v225906) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.v288993 L f).v225906 := by
  have := hV.smooth
  have := hV.w921582
  have := hV.w004176
  have w947021 : AlgebraicGeometry.Flat (w719513 T.base L f) :=
    w646006 T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      w921582 := ?_
      w388907 := ?_
      one_le_mult := hV.one_le_mult
      w004176 := ?_
      smooth := ?_
      w240350 := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.w011900 (w719513 T.base L f)))
  · exact hV.w388907.w907255
      (pullback.fst T.w011900 (w719513 T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.w011900 (w719513 T.base L f)))
  · exact w931171 T.w011900 (CommRingCat.ofHom f)
  · exact w304152 T.w011900 (CommRingCat.ofHom f) T.boundary hV.w240350

end w933046

end w947660
