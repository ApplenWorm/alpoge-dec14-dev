import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w770816 : w352152 := by
  intro hP hG hE L Ω F _ _ _ _ _ b hb w z h
  have g := hG L Ω F b hb w z h
  have h1 : w024565 b (w.comap (algebraMap Ω⟮z⟯ F)) := ⟨fun c => (h c).1, fun r => by
    obtain ⟨p, q, -, hr⟩ := g.2.2 Unit fun _ => r
    obtain ⟨k, hk⟩ := (hP L Ω b hb).w571671 (p ())
    exact ⟨_, (hr ()).1.trans hk⟩⟩
  refine ⟨h1, fun w' => ⟨fun h' r => ?_, fun h' c => ⟨?_, ?_⟩⟩, fun _ => hE L Ω F b hb Ω⟮z⟯ _ w h1 fun _ => rfl⟩
  · obtain ⟨p, q, hq, hr⟩ := g.2.2 Unit fun _ => r
    have g' := (hG L Ω F b hb w' z h').1
    have := congrArg w' (hr ()).2
    rwa [map_mul, g', g', hq, mul_one, ← (hr ()).1] at this
  · exact (h' (algebraMap Ω _ c)).trans (h c).1
  · exact (h' (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h c).2

end w439130.w902588.w984841
