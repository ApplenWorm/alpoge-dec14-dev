module
public import P.M91504
public import P.M23127
public import P.M14346
public import P.M70038
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w962152 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (f : w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.v887503 m r f →
      E.w328791 m r (E.Z ^ k)⁻¹ (E.v500975 f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := v169328 (L := L) k
  obtain ⟨c₂, hT⟩ := w094313.w842327 hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 w677183 hmn hr hch => ?_⟩
  exact hA E (w541013.v364617.mono (le_max_left _ _) hE) m r (E.v500975 f) h1 w677183 hmn (w094313.w918175 E hch) hr
    (hT E (w541013.v364617.mono (le_max_right _ _) hE) m r f h1 w677183 hmn hr hch)

end w920300.w541013

end
