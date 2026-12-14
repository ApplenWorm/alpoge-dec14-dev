import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w425910 : w413749 := by
  intro hR hE hG hL L Ω F _ _ _ _ _ b hb z hz _
  obtain ⟨w₀, h₀⟩ := hR L Ω F b hb z hz
  obtain ⟨w, hw⟩ := hE Ω⟮z⟯ F w₀
  have h : w549286 b w z := fun c =>
    ⟨(hw (algebraMap Ω _ c)).trans (h₀ c).1, (hw (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h₀ c).2⟩
  have g := hG L Ω F b hb w z h
  obtain ⟨n, v, w573381, hl⟩ := hL L Ω F b hb Ω⟮z⟯ _ g.1
  exact ⟨n, v, w573381, fun w' => (g.2.1 w').trans (hl w')⟩

end w439130.w902588.w984841
