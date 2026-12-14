module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace w439130.w979832

def w124985 (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def w878810 : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ w124985 n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end w439130.w979832
