import Mathlib
import R.M29553
import R.M55916
import R.M91027
import R.M42939
import R.M20838
import R.M63390
import R.M87107
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w067216

theorem w640592.v889274 (w012606 : w565862.{u}) (T : w933046.{u})
    (hT : T.v225906) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.w375917 Y k' q g).v225906)
    (w472461 : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), w900427 (A.comap g) y = w900427 A (g y)) :
    w640592 T Y k' q g := by
  refine ⟨?_, ?_, ?_, w472461⟩
  · exact fun J 𝒞 h𝒞 w825371 => w012606.w274248 T hT Y k' q g hT' J 𝒞 h𝒞 w825371
  · exact fun J => w012606.w836994 T hT Y k' q g hT' J
  · exact fun J => w012606.w879052 T hT Y k' q g hT' J

theorem w640592.w084264 (w012606 : w565862.{u}) (T : w933046.{u})
    (hT : T.v225906) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.w011900 = q)
    (hT' : (T.w140027 Y q g).v225906) :
    w640592 T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  have w107972 : (T.w375917 Y T.base q g).v225906 := by
    rw [w933046.w853041]
    exact hT'
  refine w640592.v889274 w012606 T hT Y T.base q g w107972 ?_
  intro A y
  exact w682443 T.base T.w011900 g A y

theorem w680821 (w012606 : w565862.{u}) :
    w142085.{u} := by
  refine w635366 w012606 ?_
  intro T hT Y q h w387345 hq hT'
  have : AlgebraicGeometry.Smooth h := w387345
  exact w640592.w084264 w012606 T hT.valid Y q h hq hT'.valid

theorem w213119 (w012606 : w565862.{u}) :
    w742462.{u} :=
  w209223 (w680821 w012606)

end w067216

end w947660

end
