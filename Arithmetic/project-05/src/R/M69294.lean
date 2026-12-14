import Mathlib
import R.M21671
import R.M17238
import R.M96559
import R.M99152

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w461099

theorem w283586 (T : w933046.{u}) (w573381 : T.v225906)
    (h : ∃ D : w302673.w308291 T,
      w302673.w780449 T D w573381.w921582 (w029786 T w573381) (w821039 T)) :
    Surjective (w830995 T w573381) := by
  have hc := (w764050 T w573381 h).covers
  rw [w668138]
  exact w763726 T.scheme (w616451 T w573381).w187987 hc

end w461099

end w947660
