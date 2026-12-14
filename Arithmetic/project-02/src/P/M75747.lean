module
public import P.M45383

namespace w439130.V.w121505

public theorem w310986 : w696579 := by
  intro hS w512847 hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12
  have hs : 𝒢.w928270 a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12⟩
  obtain ⟨N, τ, hb, hu, hl, w577065⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := w512847 F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl w577065 w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl w577065 w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end w439130.V.w121505
