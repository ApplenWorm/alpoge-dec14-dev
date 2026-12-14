import P.M71087
import P.M26075

namespace w439130.w906888.v992012
open NumberField Module w351061

def w366918 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * w647290 x + (w719260 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ w719260 2 (2 ^ 11 * (t + 2)))

end w439130.w906888.v992012
