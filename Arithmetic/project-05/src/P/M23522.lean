module
public import P.M26075

@[expose] public section

namespace w351061

def w773498 : Prop := ∀ n : ℕ, w481361 (1 / (n + 1)) (w719260 3 (12 * n + 90) : ℕ)

def w704086 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (w856042 (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def w523620 : Prop := ∀ d t : ℕ, w588642 d (1 / (t + 1)) (w719260 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end w351061
