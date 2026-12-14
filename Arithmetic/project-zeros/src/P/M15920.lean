module

public import P.M91504
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w192698 (E : w541013 L) (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.v524605 m r₁ F ∧ E.v524605 m r₂ F' ∧
    E.w431501 (F r₁) (F' r₂)

def w262670 (E : w541013 L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.v886155 m (r₁ + r₂) (q z)) ∧ ∀ z, w668408 E.w E.sc m (q z)

end w920300.w541013.w983074

end
