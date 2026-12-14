import Mathlib
import R.M77542
import R.M09307
import R.M86067
import R.M91027
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w933046

theorem w987641 (T : w933046.{u}) (hV : T.v225906) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.w011900 = q) :
    (T.w140027 Y q h).v225906 := by
  have := hV.charZero
  have := hV.smooth
  have := hV.w921582
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.w011900) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.w011900)
    infer_instance
  · exact hV.w388907.w907255 h
  · show AlgebraicGeometry.Smooth (h ≫ T.w011900)
    infer_instance
  · exact w138457 T.w011900 h T.boundary hV.w240350

end w933046

end w947660
