import P.M43311
import P.M05979

namespace w439130.v240138
open w890006

set_option linter.unusedVariables false in
theorem w365291 (h : w257931) : v587466 := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => v968951 M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := w539331 ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := w766138 M y
    exact ⟨W, hW.1, fun j hj hA => hW.v509008 (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := w364122 M i M' h
    exact ⟨π, hπ, fun y => (w586595 M i M' π y).2 e⟩

end w439130.v240138
