module
public import P.M26075

@[expose] public section

namespace w351061

def w252386 : Prop := ∀ n : ℕ, w481361 (1 / (n + 1)) (w719260 3 (36 * n + 180) : ℕ)

def w540338 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  144 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (w856042 (a * b * c)) ≤ 36 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 144)

end w351061
