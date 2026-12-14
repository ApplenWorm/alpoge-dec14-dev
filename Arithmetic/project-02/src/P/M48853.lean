import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : w753444 L} {V : w815563 F S} {f : F}

theorem w818436 {D E l : L} (h : D ≠ 0 ∨ E ≠ 0) (h0 : D + l * E = 0) :
    l = -D / E := by
  rcases eq_or_ne E 0 with hE | hE
  · subst hE
    simp only [mul_zero, add_zero] at h0
    exact absurd h0 (h.resolve_right (by simp))
  · field_simp
    linear_combination h0

theorem w088211 (hb : w338792 L b) (hK : V.w549041 b f) (P : Finset (S.w931005 × S.w931005))
    (hP : ∀ p ∈ P, V.w799124 f p.1 ∧ V.w799124 f p.2 ∧ ∃ a ∈ V.A Ω f, V.ev p.1 a ≠ V.ev p.2 a) :
    ∃ g ∈ V.A Ω f, ∀ p ∈ P, V.ev p.1 g ≠ V.ev p.2 g := by
  have : CharZero L := hb.char
  obtain ⟨R, hR⟩ := hK.ring
  have hA : ∀ a, a ∈ V.A Ω f ↔ a ∈ R := fun a => by rw [← hR]; rfl
  induction P using Finset.induction_on with
  | empty => exact ⟨0, (hA 0).2 R.zero_mem, by simp⟩
  | insert q P hq ih =>
    obtain ⟨g, hg, w220496⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨-, -, a, ha, hqa⟩ := hP q (Finset.mem_insert_self q P)
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ((insert q P).image fun p =>
      -(V.ev p.1 g - V.ev p.2 g) / (V.ev p.1 a - V.ev p.2 a))
    have hc : w220534 Ω l ∈ V.A Ω f := hK.const _ (hb.v159485 l)
    have hla : w220534 Ω l * a ∈ V.A Ω f := (hA _).2 (R.mul_mem ((hA _).1 hc) ((hA _).1 ha))
    have w000881 : ∀ β, V.w799124 f β → V.ev β (g + w220534 Ω l * a) = V.ev β g + l * V.ev β a := by
      intro β hβ
      rw [hK.w265443 β hβ g hg _ hla, hK.w254328 β hβ _ hc a ha, hK.w046667 β _ l (by simp)]
    refine ⟨g + w220534 Ω l * a, (hA _).2 (R.add_mem ((hA _).1 hg) ((hA _).1 hla)), fun p hp => ?_⟩
    obtain ⟨hp1, hp2, -⟩ := hP p hp
    rw [w000881 _ hp1, w000881 _ hp2]
    intro h
    have hDE : V.ev p.1 g - V.ev p.2 g ≠ 0 ∨ V.ev p.1 a - V.ev p.2 a ≠ 0 := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inr (sub_ne_zero.2 hqa)
      · exact Or.inl (sub_ne_zero.2 (w220496 p hp))
    exact hl (Finset.mem_image.2
      ⟨p, hp, (w818436 hDE (by linear_combination h)).symm⟩)

theorem w244139 : w700125 := by
  intro w686387 L Ω F _ _ _ _ _ _ b S V hb hV f B hf hB
  have hK := w686387 L Ω F b S V hb hV f hf
  obtain ⟨g, hg, hsep⟩ := w088211 hb hK
    ((B ×ˢ B).filter fun p => ¬V.w993481 Ω f p.1 p.2) (by
      intro p hp
      obtain ⟨hp, hng⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine ⟨hB _ h1, hB _ h2, ?_⟩
      by_contra h
      exact hng ⟨hB _ h1, hB _ h2, fun a ha => by_contra fun w713276 => h ⟨a, ha, w713276⟩⟩)
  refine ⟨g, hg, fun β hβ β' hβ' h => ?_⟩
  by_contra hng
  exact hsep (β, β') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hβ, hβ'⟩, hng⟩) h

end w439130.w902588.w984841
