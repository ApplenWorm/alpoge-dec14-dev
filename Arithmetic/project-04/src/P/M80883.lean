import Mathlib
import P.M62824
import P.M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G

open MvPolynomial

def w674066 : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(w733392.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      w061632 ((⇑(w733392.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end w733392.G
