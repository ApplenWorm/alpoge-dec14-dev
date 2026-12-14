module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w215328 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q w397086 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero w397086]
    (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086)
    (hU : w369767 fun o => (B' o, Z o)) :
    ∃ A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂, w369767 fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := w357961.w080701.w264918 (w502244.Box fun _ : w386538 Φ β r => Q₂) hU.1
  exact ⟨E, w250976.2 ⟨hE, hU, hI⟩⟩

end w920300.v468098.w990366.w027765
