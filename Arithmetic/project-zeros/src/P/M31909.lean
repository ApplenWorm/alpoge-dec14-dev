module

public import P.M57269
public import P.M08298

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w745168

theorem w188270 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w377017 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (s : Finset σ) (u v : σ → X) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w188270 u v s.toList

theorem w687093 {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : w131897 → (α ⊕ β → Γ) × Φ) (w512847 : w369767 Z) : w369767 fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := w920300.v477383.w723595 w920300.v477383.w668252 Z w512847
  have h₂ := w920300.v477383.w723595 (w920300.v477383.w546029 (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact w920300.v477383.w723595 w920300.v477383.w668252 _ h₂

end w745168

end w920300
