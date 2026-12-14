import P.M46157
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

theorem w817879 {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem w008015 : w928966 := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE w094007 w385405
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.w672110 L Ω F t hB X b).2 S M.tow815563 hM.tow398337 i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.tow398337.w130503 (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, w877358 L (S.w219720 C i)),
      (M.v955376 I sp p).Over x β'' ↔ (M.v955376 I sp p).Over x (I.w224517 β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.w460929 β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.w460929 β''))
  have w621496 : ∀ β : S.w931005, S.w224517 β ∈ S.v259673 → β ∈ S.v259673 := fun β hb =>
    (w474164 S β).2 (fun h3 => ((w474164 S _).1 hb) (by rw [S.w460929, h3]))
  rcases w385405.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.w224517 (S.w570199 C β) = S.v175610 C e0 none := I.head e0
      have hs : ∀ x, (M.v955376 I sp p).Over x (S.w570199 C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact w385405.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.v955376 I sp p).v (I.w224517 (S.w570199 C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.w224517 β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (w094007 e0) none a e' e d hm h1 hd
      have key : I.v801653.w224517 (S.w570199 C β) = S.v175610 C e0 none := hk
      rw [key, w817879 hs]
      split_ifs with hc
      swap
      · exact absurd ((w385405.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.w224517 β ∈ E
      ·
        let e0 : E := ⟨S.w224517 β, h'⟩
        have hk : I.w224517 (S.w570199 C β) = S.v175610 C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.w460929] at t
          exact t
        have hs : ∀ x, (M.v955376 I sp p).Over x (S.w570199 C β) ↔ M.Over x (S.w224517 β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact w385405.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.v955376 I sp p).v (I.w224517 (S.w570199 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.w224517 β).1
        have w860464 : M.v (S.w224517 (S.w224517 β)).1 (e • a) = 1 := by rw [S.w460929]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.w224517 β) (hE _ h').1 (c (S.w224517 β)) (C e0) (w094007 e0) (some 0) a e' d e
          hm hd w860464
        have key : I.v801653.w224517 (S.w570199 C β) = S.v175610 C e0 (some 0) := hk
        rw [key, w817879 hs]
        split_ifs with hc
        swap
        · exact absurd ((w385405.nodes.1 β).2 (w621496 β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.w460929, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.w224517 β).1 (e' • a) = 1 := by
          have h3 : (M.v955376 I sp p).v (I.w224517 (S.w570199 C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.v801653.w224517 (S.w570199 C β) = S.w570199 C (S.w224517 β) := hk
        rw [key, w817879 (w385405.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((w385405.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((w385405.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [w817879 (w385405.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.w224517 (S.v175610 C e0 none) = S.w570199 C e0.1 := by rw [← I.head e0, I.w460929]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.v955376 I sp p).v (I.w224517 (S.v175610 C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.w224517 e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (w094007 e0) none a e e' d h1 h2' hd
      have key : I.v801653.w224517 (S.v175610 C e0 none) = S.w570199 C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((w385405.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.w224517 (S.v175610 C e0 (some 0)) = S.w570199 C (S.w224517 e0.1) := by rw [← I.tail e0, I.w460929]
        have h2' : M.v (S.w224517 e0.1).1 (e' • a) = 1 := by
          have h3 : (M.v955376 I sp p).v (I.w224517 (S.v175610 C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (w094007 e0) (some 0) a e d e' h1 hd h2'
        have key : I.v801653.w224517 (S.v175610 C e0 (some 0)) = S.w570199 C (S.w224517 e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((w385405.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.v175610 C e0 (some l') ∉ I.v801653.v259673 := fun hn => by
          rcases (w385405.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.w224517 e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (w094007 e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end w439130.w902588.w281130
