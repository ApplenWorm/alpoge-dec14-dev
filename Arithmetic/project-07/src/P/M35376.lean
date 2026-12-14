import P.M35199

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def w335713 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y) (w502878 T) θ ≤
    w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) y') (w502878 T') θ

end w439130.w949381
