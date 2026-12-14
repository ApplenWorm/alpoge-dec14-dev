module

public import P.M80458

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w541013

variable (E : w541013 L)

def v167553 (f : w263970 L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.w646443,
    ∑ k ∈ (Finset.Icc 1 E.w646443).filter (fun k => j + k * E.m₁ < E.w646443),
      E.w348346 * E.w368455 j * (f (E.w196953 ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end w541013

end w920300
