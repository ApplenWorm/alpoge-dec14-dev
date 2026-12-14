import P.M30931
import P.M52054
import P.M88334
import P.M66675
import P.M96639
import P.M24930
import P.M42582
import P.M23238
import P.M15688
import P.M83964
import P.M69347
import P.M52806

namespace w439130.w906888
open w439130.D

theorem w462699 {B : ℕ → ℕ} (hB : w984917 B) : w455397 (w768112 B) :=
  w911451 _ _ _ _ _ w857439 w947659 w811145 w870605 w709700 w017148 hB

theorem w213652 {B : ℕ → ℕ} (hB : w984917 B) :
    w151421 fun a N _ => 9 * w768112 B a N * (w768112 B a N).factorial :=
  w883265 _ w460597 (w462699 hB)

theorem w703744 {B : ℕ → ℕ} (hB : w984917 B) (hU : w845435.w970938)
    (hG : w845435.w768806) (hC : w845435.w154517) (hD : w845435.v269328)
    (hO : w845435.w462383) : w917941 (w975576 (w768112 B)) :=
  w299090 _ w857439 (w778390 w199688 hU hG hC hD hO)
    (w462699 hB)

end w439130.w906888
