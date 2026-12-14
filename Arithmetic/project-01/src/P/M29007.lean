import P.M71087
import P.M26075

namespace w439130.v274497
open NumberField Module w351061

def w412950 (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def w104713 : Prop := ∀ r n : ℕ, w412950 r n (w719260 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (w719260 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end w439130.v274497
