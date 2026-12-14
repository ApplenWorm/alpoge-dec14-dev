import P.M35916
import P.M15573
import P.M31949

namespace w439130.w335420
open w439130.V w439130.w777336

theorem w152284 : w432065 := by
  have h := w635294 w652370 _ _ w229485
  beta_reduce at h
  have closed := (w323511 (w480770 v480369.w522146)).2
  unfold w548268 at closed
  exact closed h

theorem w333551 : w405105 := (w238077 w652370).2.2 w152284

theorem w204583 (g j : ℕ) : w121505.w752950 g j ≤ w121505.w544595 g j :=
  w405656 v480369.w522146 g j

end w439130.w335420
