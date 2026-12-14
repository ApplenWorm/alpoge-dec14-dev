import Mathlib
import P.M42693
import P.M70707

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425
noncomputable section

theorem w725630 {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end w955610
