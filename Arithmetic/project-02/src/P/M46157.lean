import P.M36065

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def w809234 (S : w753444 L) (E : Finset S.w931005) (C : E → v468098 L Ω F) :
    (Σ i, w877358 L (S.w219720 C i)) → Σ i, w877358 L (S.w219720 C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.w931005) ∈ E then S.v175610 C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.w224517 ⟨i, P⟩ ∈ E then S.v175610 C ⟨S.w224517 ⟨i, P⟩, h'⟩ (some 0)
    else S.w570199 C (S.w224517 ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.w570199 C e.1
    else if P = (C e).pt (some 0) then S.w570199 C (S.w224517 e.1)
    else ⟨.inr e, P⟩

section
variable (S : w753444 L) (E : Finset S.w931005) (C : E → v468098 L Ω F)

theorem w475584 (β : S.w931005) : w809234 S E C (S.w570199 C β) =
    if h : β ∈ E then S.v175610 C ⟨β, h⟩ none
    else if h' : S.w224517 β ∈ E then S.v175610 C ⟨S.w224517 β, h'⟩ (some 0)
    else S.w570199 C (S.w224517 β) := rfl

theorem w833909 (e : E) (l : Option L) : w809234 S E C (S.v175610 C e l) =
    if (C e).pt l = (C e).pt none then S.w570199 C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.w570199 C (S.w224517 e.1)
    else S.v175610 C e l := rfl

def w738300 : (Σ i, w877358 L (S.w219720 C i)) → Option S.w931005
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def w398727 : (Σ i, w877358 L (S.w219720 C i)) → Option (Σ e : E, w877358 L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem w122268 {β β' : S.w931005} (h : S.w570199 C β = S.w570199 C β') : β = β' := by
  have := congrArg (w738300 S E C) h
  simpa [w738300, w753444.w570199] using this

theorem w926919 {e e' : E} {l l' : Option L} (h : S.v175610 C e l = S.v175610 C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (w398727 S E C) h
  simp only [w398727, w753444.v175610, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem w991397 (β : S.w931005) (e : E) (l : Option L) : S.w570199 C β ≠ S.v175610 C e l := by
  intro h
  have := congrArg (w738300 S E C) h
  simp [w738300, w753444.w570199, w753444.v175610] at this

theorem w065140 (β : S.w931005) : (S.w570199 C β).1 = .inl β.1 := rfl
theorem w116504 (e : E) (l : Option L) : (S.v175610 C e l).1 = .inr e := rfl

end

theorem w474164 (S : w753444 L) (β : S.w931005) : β ∈ S.v259673 ↔ S.w224517 β ≠ β := by
  simp [w753444.v259673]

theorem w762980 : w477941 := by
  intro L Ω F _ _ _ _ S E C hE
  have w312570 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have w143865 : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using w312570 e h
  have w339905 : ∀ e : E, S.w224517 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have w175444 : ∀ e : E, w809234 S E C (S.v175610 C e none) = S.w570199 C e.1 := by
    intro e; rw [w833909]; simp
  have w564902 : ∀ e : E, w809234 S E C (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1) := by
    intro e; rw [w833909]; simp [w143865 e]
  have w971793 : ∀ (e : E) l, l ≠ 0 → w809234 S E C (S.v175610 C e (some l)) = S.v175610 C e (some l) := by
    intro e l hl; rw [w833909]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using w312570 e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using w312570 e h)
    simp [h1, h2]
  have w140201 : ∀ β (h : β ∈ E), w809234 S E C (S.w570199 C β) = S.v175610 C ⟨β, h⟩ none := by
    intro β h; rw [w475584]; simp [h]
  have w853753 : ∀ β, β ∉ E → ∀ h' : S.w224517 β ∈ E, w809234 S E C (S.w570199 C β) = S.v175610 C ⟨S.w224517 β, h'⟩ (some 0) := by
    intro β h h'; rw [w475584]; simp [h, h']
  have w719751 : ∀ β, β ∉ E → S.w224517 β ∉ E → w809234 S E C (S.w570199 C β) = S.w570199 C (S.w224517 β) := by
    intro β h h'; rw [w475584]; simp [h, h']
  have cases : ∀ β' : Σ i, w877358 L (S.w219720 C i), (∃ β, β' = S.w570199 C β) ∨ ∃ e l, β' = S.v175610 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [w753444.v175610, hl]⟩
  have w820628 : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨w809234 S E C, ?_, ?_, ?_, w719751, fun e => w140201 e.1 e.2, ?_, w971793⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [w140201 β h, w175444]
      · by_cases h' : S.w224517 β ∈ E
        · rw [w853753 β h h', w564902, S.w460929]
        · rw [w719751 β h h', w719751 _ h' (by rwa [S.w460929]), S.w460929]
    · rcases w820628 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [w175444, w140201 e.1 e.2]
      · rw [w564902, w853753 _ (w339905 e) (by rw [S.w460929]; exact e.2)]
        simp only [S.w460929]
      · rw [w971793 e l' hl, w971793 e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.w570199 C)).union
      (Set.finite_range fun p : E × Bool => S.v175610 C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.w224517 β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [w719751 β h (by rwa [hb]), hb])
    · right
      rcases w820628 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (w971793 e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [w140201 β h, w116504, w065140]; simp
      · by_cases h' : S.w224517 β ∈ E
        · rw [w853753 β h h', w116504, w065140]; simp
        · rw [w719751 β h h'] at hβ' ⊢
          rw [w065140, w065140]
          have hb : S.w224517 β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases w820628 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [w175444, w116504, w065140]; simp
      · rw [w564902, w116504, w065140]; simp
      · exact (hβ' (w971793 e l' hl)).elim
  · intro e
    have := w853753 (S.w224517 e.1) (w339905 e) (by rw [S.w460929]; exact e.2)
    rw [this]
    simp only [S.w460929]

end w439130.w902588.w281130
