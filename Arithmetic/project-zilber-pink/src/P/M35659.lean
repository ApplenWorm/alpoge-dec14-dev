module

public import P.M30154
public import P.M81179

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem w722610.w912216 (P : w722610) : Nonempty v359527 := by
  obtain ⟨W, hW, w403448⟩ := w211254
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.w706105 W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.w218559 h hW).v153612 w982588
  obtain ⟨w176867, w828703⟩ := w403448 P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.w218559 h hW, r, gen, hl.v227210 h hW r, hl.add h hW r, hl.lift h hW r,
    hl.w453896 h hW r⟩, hl.v666667 h hW r, w176867, w828703⟩⟩
end w357961
