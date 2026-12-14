import P.M91011

namespace w439130.w906888
open w351061

def w984376 : Prop := ∀ (P : w351061.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.w743066 f) (B : ℕ), ∀ d : ℕ,
    P.w983143 m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def w989021 : Prop := ∀ (P : w351061.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ (U : P.w743066 f) (C : ℝ), ∀ d : ℕ, P.w983143 m k U d ε fun L => C * (1 + L)

end w439130.w906888
