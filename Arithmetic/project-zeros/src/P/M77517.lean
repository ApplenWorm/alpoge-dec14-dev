module

public import P.M95856
public import P.M09036
public import P.M94022

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w091319 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → w668408 E.w E.sc m q → E.w450967 m (2 * r) q →
      w369767 X →
      w225675 (E.v911147 σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ :=
  w163983

end w920300.w541013.w777362

end
