import Mathlib
import P.M21610
set_option autoImplicit false

namespace w810138

theorem w478083 : w716995 := by
  intro w694619 w388331 w383172 g
  obtain ⟨c, hc, w399197⟩ := w388331 g
  obtain ⟨c', η, hc', w601026, hη, w815496⟩ := w383172 g c hc
  obtain ⟨M₀, w140021, w378092⟩ := w694619 g c' hc'
  refine ⟨M₀, w140021, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := w378092 M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', w601026, hη, w399197, w815496, hbase⟩

end w810138
