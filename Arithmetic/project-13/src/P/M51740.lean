import P.M71569
import P.M26213

namespace w439130.E
open v896959 w351061

namespace w980052

variable {h y c c' a b : ℕ}

theorem w098372.exp (ha : w098372 h y c a) : w098372 (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : w098372 h y 0 k)
include hy hk

omit hy hk

end w980052
open w980052

end w439130.E
