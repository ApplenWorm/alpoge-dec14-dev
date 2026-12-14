import P.M46157
import P.M54676

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

theorem w645119 : w804246 := by
  intro G K hMI w491196 L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE w094007 w385405
  have w339905 : ∀ e : E, S.w224517 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (w094007 e).w570589.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have m768693 := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (w094007 e).w570589 (w094007 e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (w094007 e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((m768693 e').2.1 i)
    · exact absurd h ((m768693 e).2.1 i')
    · have h2 : M.w655218 b.1 e'.1 (c e'.1) (C e).m := by
        have := (w094007 e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (m768693 e).2.2.1 e'.1 (c e'.1) (hc e') (w094007 e').w570589 h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (w339905 e)
  · rintro (i | e)
    · exact hM.w315292 i
    · exact (w094007 e).verts.w315292 ()
  · rintro (i | e)
    · exact hM.w574632 i
    · exact (w094007 e).verts.w574632 ()
  · rintro (i | e)
    · exact hM.w369072 i
    · exact (w094007 e).verts.w369072 ()
  · rintro (i | e)
    · exact hM.w156057 i
    · exact (w094007 e).verts.w156057 ()
  · rintro (i | e)
    · exact hM.w429765 i
    · exact (w094007 e).verts.w429765 ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (w094007 e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.v129527 e.1, w a ≤ 1) → ∃ β' : I.v801653.w931005, ∀ a ∈ (M.v955376 I sp p).v129527 β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := w491196 L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (w094007 e) w hw he
      refine ⟨S.v175610 C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((w385405.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.v801653.w224517 (S.v175610 C e none) = S.w570199 C e.1 := by
          show I.w224517 (S.v175610 C e none) = S.w570199 C e.1
          rw [← I.head e, I.w460929]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.v801653.w224517 (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1) := by
          show I.w224517 (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1)
          rw [← I.tail e, I.w460929]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.w224517 β ∈ E
      · exact edge ⟨S.w224517 β, h2⟩ (by rw [M.w873980]; exact hβ)
      · refine ⟨S.w570199 C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((w385405.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.v801653.w224517 (S.w570199 C β) = S.w570199 C (S.w224517 β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end w439130.w902588.w281130
