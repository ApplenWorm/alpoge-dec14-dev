import P.M06185
import P.M84302

namespace v790910.v297605

open NumberField w217432
variable {K : w870640} [NumberField K] {w : w793557 K}

theorem w250224 (E : v200799 w) {N : ℕ} (hw : ¬ w385141 w N) {g : v419327 K} (hg : E.w521768 g) {z : w340002}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using w198529 E hw hg hz

end v790910.v297605
