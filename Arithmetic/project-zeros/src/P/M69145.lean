module

public import P.M87742
public import P.M52477
public import P.M79283

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w346481 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      dist F.w199037 F.x' ≤ E.g.β * (E.Z ^ k)⁻¹ ∧ E.S.w907786 F.w199037 = 0 :=
  w113671.w785591 hH

end w920300.w541013

end
