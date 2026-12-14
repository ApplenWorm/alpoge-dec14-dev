import P.M46157

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def w960566 {S : w753444 L} (M : w289150 Ω F S) (E : Finset S.w931005) (C : E → v468098 L Ω F) (x : w877358 Ω F) :
    Σ i, w877358 L (S.w219720 C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.v175610 C h.choose ((C h.choose).τ x) else S.w570199 C (M.sp x)

def w799417 {S : w753444 L} (M : w289150 Ω F S) (E : Finset S.w931005) (C : E → v468098 L Ω F) :
    (Σ i, w877358 L (S.w219720 C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem w613225 (S : w753444 L) {β β' : S.w931005} (h : S.w224517 β = S.w224517 β') : β = β' := by
  rw [← S.w460929 β, h, S.w460929]

theorem w702404 : w203209 := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have w312570 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have w339905 : ∀ e : E, S.w224517 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have w571671 : ∀ x (e : E) (β : S.w931005), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.w224517 β = e.1 := by
    intro x e β h h'
    unfold w289150.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.w460929])
    · exact Or.inl (w613225 S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases w571671 x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (w339905 e')
  have w685630 : ∀ x (e : E), M.Over x e.1 → w960566 M E C x = S.v175610 C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold w960566
    rw [dif_pos hh]
    rw [he]
  have w343632 : ∀ x, (¬∃ e : E, M.Over x e.1) → w960566 M E C x = S.w570199 C (M.sp x) := by
    intro x h
    unfold w960566
    rw [dif_neg h]
  have w036515 : ∀ e : E, I.w224517 (S.v175610 C e none) = S.w570199 C e.1 := by
    intro e; rw [← I.head e, I.w460929]
  have w488165 : ∀ e : E, I.w224517 (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1) := by
    intro e; rw [← I.tail e, I.w460929]
  have cases : ∀ β' : Σ i, w877358 L (S.w219720 C i), (∃ β, β' = S.w570199 C β) ∨ ∃ e l, β' = S.v175610 C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [w753444.v175610, hl]⟩
  have w820628 : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨w960566 M E C, w799417 M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show w960566 M E C x = S.w570199 C β ∨ w960566 M E C x = I.w224517 (S.w570199 C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [w685630 x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (w991397 S E C _ _ _)
        · exact absurd h2.symm (w991397 S E C _ _ _)
      · intro h2
        rcases w571671 x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [w343632 x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (w122268 S E C h2)
        · exact Or.inr (w122268 S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show w960566 M E C x = S.v175610 C e l ∨ w960566 M E C x = I.w224517 (S.v175610 C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', w681963⟩ := hx
      rw [w685630 x e' w681963]
      constructor
      · intro h2
        have main : S.v175610 C e' ((C e').τ x) = S.v175610 C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := w926919 S E C h3
          exact ⟨w681963, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases w820628 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [w036515] at h2; exact absurd h2.symm (w991397 S E C _ _ _)
          · rw [w488165] at h2; exact absurd h2.symm (w991397 S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e w681963 h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [w343632 x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact w991397 S E C _ _ _ h2
        · rcases w820628 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [w036515] at h2
            exact hx ⟨e, Or.inl (w122268 S E C h2)⟩
          · rw [w488165] at h2
            exact hx ⟨e, Or.inr (w122268 S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact w991397 S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using w312570 e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      w312570 e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (w474164 I.v801653 _).trans ?_
    show I.w224517 (S.w570199 C β) ≠ S.w570199 C β ↔ _
    rw [w474164]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [w474164] at this
      exact ⟨fun _ => this, fun _ h2 => w991397 S E C _ _ _ h2.symm⟩
    · by_cases h' : S.w224517 β ∈ E
      · have t := I.tail ⟨S.w224517 β, h'⟩
        simp only [S.w460929] at t
        rw [t]
        have := (hE _ h').1
        rw [w474164, S.w460929] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => w991397 S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (w122268 S E C h3)⟩
  ·
    intro e l
    refine (w474164 I.v801653 _).trans ?_
    show I.w224517 (S.v175610 C e l) ≠ S.v175610 C e l ↔ _
    rcases w820628 l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [w036515]
      simp only [true_or, iff_true]
      exact w991397 S E C _ _ _
    · rw [w488165]
      simp only [or_true, iff_true]
      exact w991397 S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end w439130.w902588.w281130
