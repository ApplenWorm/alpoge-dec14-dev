import P.M91011

namespace w439130.v810589
open w351061

def w656731 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.w743066 f) (B : ℝ), ∀ d, ∃ C : ℝ, P.w983143 m k U d ε fun L => B * (L / d) + C

end w439130.v810589
