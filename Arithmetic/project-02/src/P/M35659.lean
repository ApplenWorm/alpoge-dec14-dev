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
  obtain ⟨W, hW, pow⟩ := w211254
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.w706105 W (hyperfilter ℕ)
  have h := hl.w218559 h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.v153612 w982588
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.v227210 h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.w453896 h𝒰 hW r⟩,
    hl.v666667 h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end w357961
