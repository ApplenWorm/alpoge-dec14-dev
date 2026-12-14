import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w478067 : w285332 := by
  intro hG w436837 w512847 hL L Ω F _ _ _ _ _ _ b S V hb hV f w hn hw hf
  have ch := w436837 L Ω F b S V hb hV f hn.full
  rcases (w512847 L Ω F b S V hb hV f hn.full).2 w hw hf with ⟨i, rfl⟩ | ⟨β, hβ, h⟩
  · obtain ⟨P, hP, -⟩ := (ch.fibre 0).2 i
    exact ⟨⟨i, P⟩, hP, fun h => absurd ((hG L Ω F b hb _ f).2 (ch.w290733 i)).1 h.ne, fun a ha => ha.2.1⟩
  · refine ⟨β, hβ, fun h1 => by_contra fun h2 => ?_, fun a ha => ?_⟩
    · have := w.map_sub_lt h1 (h f ch.self)
      rw [sub_sub_cancel, hw, hb.const _ h2] at this
      exact lt_irrefl _ this
    · obtain ⟨s, hs, h1, h2⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
      have h3 := w.map_one_add_of_lt (h s hs)
      have h4 := (ch.val _ h2 w hw hf).1
      simp only [h1, w220534, map_one, add_sub_cancel] at h3
      rwa [map_mul, h3, one_mul] at h4

end w439130.w902588.w984841
