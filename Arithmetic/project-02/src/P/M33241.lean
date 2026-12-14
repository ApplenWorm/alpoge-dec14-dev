import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : w753444 L} {V : w815563 F S} {β : S.w931005}

theorem w084238 (hV : w398337 b V) {a : F} (h : V.v β.1 a < 1) : V.w929671 β a :=
  ⟨h.le, Or.inl ((hV.w156057 _ _ h.le).2 h)⟩

theorem w268213 {a : F} (h : V.w929671 β a) : V.w799124 a β := β.2.w826404 (by norm_num) h.2

theorem w454966 (hC : w325526) {a : F} : V.w929671 β a ↔ V.v β.1 a ≤ 1 ∧ V.w799124 a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, w268213 h, (β.2.v089108 hC (w268213 h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.v089108 hC h.2.1).1 h.2.2⟩⟩

theorem w632997 (hC : w325526) (hV : w398337 b V) {a a' : F} (h : V.w929671 β a) (h' : V.w929671 β a') :
    V.w929671 β (a + a') :=
  ⟨hV.w924352 h.1 h'.1, by rw [hV.w315292 _ _ _ h.1 h'.1]; exact hC.w252861 _ _ _ _ _ _ h.2 h'.2⟩

theorem w168563 (hC : w325526) (hV : w398337 b V) {a a' : F} (h : V.w929671 β a) (h' : V.w929671 β a') :
    V.w929671 β (a - a') :=
  ⟨hV.w719955 h.1 h'.1, by rw [hV.w286203 h.1 h'.1]; exact β.2.w305260 hC.w633397 hC.w252861 h.2 h'.2⟩

theorem w483139 (hC : w325526) (hV : w398337 b V) {a a' : F} (h : V.w929671 β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.w799124 a' β) : V.w929671 β (a * a') :=
  ⟨hV.w585049 h.1 h1, by rw [hV.w574632 _ _ _ h.1 h1]; simpa using β.2.w058150 hC.w633397 h.2 h2⟩

theorem w573484 (hC : w325526) (hb : w338792 L b) (hV : w398337 b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.w799124 (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold w815563.w799124
  rw [hV.w692426 (hb.v159485 l) hl]
  exact β.2.w133803 hC.w041664 l

theorem w282934 (hC : w325526) (hV : w398337 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.w799124 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.w799124 a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.w799124 (a + a') β :=
  ⟨hV.w924352 h.1 h'.1, by
    unfold w815563.w799124; rw [hV.w315292 _ _ _ h.1 h'.1]; exact hC.w252861 _ _ _ _ _ _ h.2 h'.2⟩

theorem w919850 (hC : w325526) (hV : w398337 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.w799124 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.w799124 a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.w799124 (a * a') β :=
  ⟨hV.w585049 h.1 h'.1, by
    unfold w815563.w799124; rw [hV.w574632 _ _ _ h.1 h'.1]; simpa using β.2.w058150 hC.w633397 h.2 h'.2⟩

theorem w635502 (hC : w325526) (hb : w338792 L b) (hV : w398337 b V) {c : Ω} :
    V.w929671 β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => w084238 hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.w692426 (hb.v159485 l) hl] at h2
  simpa [β.2.w493646 hC.w041664 h2] using hl

theorem w310949 (hC : w325526) (hb : w338792 L b) (hV : w398337 b V) : ¬V.w929671 β 1 := by
  simpa using (w635502 (β := β) (c := 1) hC hb hV).not

theorem w781289 (hC : w325526) (hV : w398337 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.w799124 a β) (h' : ¬V.w929671 β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.w799124 a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (w084238 hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.w978195 h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold w815563.w799124
  rw [hV.w675989 h1]
  refine β.2.w981085 hC h0 ?_
  have h2 := (β.2.w428718 h0).1 h.2
  have h3 : ¬(1 ≤ β.2.v121985 (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem w827204 (hC : w325526) (hV : w398337 b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.w799124 a β) : V.w929671 β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.w978195 h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.w675989 h, β.2.w926864 hC.w633397 h0]
  have : ¬(0 ≤ β.2.v121985 (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem w908525 (hC : w325526) (hb : w338792 L b) (hV : w398337 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.w799124 a β) :
    V.w929671 β (a - w220534 Ω (V.ev β a)) := by
  have h1 : V.v β.1 (w220534 Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.v159485 _
  refine ⟨hV.w719955 h.1 h1, ?_⟩
  rw [hV.w286203 h.1 h1, hV.w369072]
  exact β.2.w424189 hC h.2

theorem w882890 (hC : w325526) (hb : w338792 L b) (hV : w398337 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.w799124 a β)
    (c : Ω) : V.w929671 β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← w635502 (β := β) hC hb hV, map_sub]
  have h1 := w908525 hC hb hV h
  exact ⟨fun h2 => by simpa using w168563 hC hV h1 h2, fun h2 => by simpa using w168563 hC hV h1 h2⟩

end w439130.w902588.w984841
