module
public import P.M62837
public import P.M93467
public import P.M54693
public import P.M13905

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w670120
open w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w535092 {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.v968609 S) (hS' : h.W.v968609 S') : h.W.v968609 (S.w530411 S') := by
  exact v747052.v968609.w530411 hS hS'

theorem w158285 {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.v968609 (U j)) :
    h.W.v968609 (w904492.w264436 U) := by
  exact w904492.w689281.w739496 hU

theorem w385546 {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.v968609 U) :
    h.W.v968609 (v747052.Sub.pow κ U) := by
  rw [← w904492.w151658.w389757]
  exact w904492.w689281.w739496 fun _ => hU

end w670120
end w883580.Field
