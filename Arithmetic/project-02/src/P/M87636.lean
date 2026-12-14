import P.M83051

namespace w439130.w902588

open scoped Classical

theorem w880441 : w861474 := by
  intro k _ hk hc
  refine ⟨hk, hc, RatFunc.X, RatFunc.transcendental_X, ?_⟩
  have : FunctionField k (RatFunc k) := Module.Finite.self (RatFunc k)
  exact FunctionField.FiniteDimensional.adjoin_X

end w439130.w902588
