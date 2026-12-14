import Mathlib
import P.M33870

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

noncomputable def w194233 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) : ℂ :=
  ∏ v ∈ A, w527396 (embedding_of_isReal v.2 x)

noncomputable def w956968 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - A.card) * Gammaℝ (s + 1) ^ A.card * Gammaℂ s ^ nrComplexPlaces K

noncomputable def w801888 (S : Set K) (W : K → ℂ) (s : ℂ) : ℂ :=
  ∑' x : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
    W x * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)

def v394382 (S : Set K) : Set K :=
  {b | ∀ a ∈ S, ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z}

noncomputable def w195822 (Λ M : AddSubgroup K) (w : K → ℂ) (b : K) : ℂ :=
  (Nat.card (Λ ⧸ M.addSubgroupOf Λ) : ℂ)⁻¹ *
    ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, w ((Quotient.out r : Λ) : K) *
      exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * b) : ℚ) : ℂ))

noncomputable def v384309 (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) : ℂ :=
  ∑' a : S, w a * (∏ v ∈ A, ((embedding_of_isReal v.2 (a : K) : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * y v * v (a : K) ^ 2 : ℝ) : ℂ))

end w838313

end v648205
