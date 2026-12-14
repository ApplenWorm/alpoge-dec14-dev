import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w982189 : w260885 := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.v951725
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.v259673.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end w439130.w902588.w984841
