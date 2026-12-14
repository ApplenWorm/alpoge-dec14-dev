module

public import P.M98607
public import P.M54107
import P.M28794

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

theorem w752943 {F : Flat} (hF : F.w735106) {r : w879198 (w142571 w656522) (w142571 w656522)} (h : w375746 F r)
    (h0 : w333854 r) {I I' : Finset w656522} (hd : Disjoint I I') : Nonempty (w778730 r I I') := by
  obtain ⟨F', hF', hm⟩ := w410105 F hF
  exact v287214.v232698.w752943 ⟨hm, hF, hF', h, h0⟩ hd

end w357961.v174784
