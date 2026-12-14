import P.M40020

namespace w439130.w705092.Order

variable {d : ℕ}

private lemma w846626 (a b : Fin d) :
    v791119 (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [v791119]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma w163327 (y : Option (Fin d)) : v791119 none y = 0 := rfl

private lemma w944047 (x : Option (Fin d)) : v791119 x none = 0 := by
  cases x <;> rfl

private lemma w363341 (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (w374205 : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    v791119 x y + v791119 y z - v791119 x z = 1 ∨ v791119 x y + v791119 y z - v791119 x z = -1 := by
  have w107972 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at w374205
  · simp at hx
  · simp at hx
  · have := w107972 a b (hyz a rfl b rfl)
    simp only [w163327, w846626]
    split_ifs <;> omega
  · simp at w374205
  · have := w107972 c b (hxz c rfl b rfl)
    simp only [w163327, w944047, w846626]
    split_ifs <;> omega
  · have := w107972 c a (hxy c rfl a rfl)
    simp only [w944047, w846626]
    split_ifs <;> omega
  · have := w107972 a b (hyz a rfl b rfl)
    have := w107972 c b (hxz c rfl b rfl)
    have := w107972 c a (hxy c rfl a rfl)
    simp only [w846626]
    split_ifs <;> omega

private lemma w496817 (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    v791119 x (some a) + v791119 (some a) z - v791119 x z = 1 := by
  have w107972 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := w107972 b a fun h => hza (h ▸ rfl)
    simp only [w163327, w846626]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [w944047, w846626]
    split_ifs <;> omega
  · have := hxa c rfl
    have := w107972 b a fun h => hza (h ▸ rfl)
    have := w107972 c b (hxz c rfl b rfl)
    simp only [w846626]
    split_ifs <;> omega

private lemma w215962 : v333374 ([] : List (Fin d)) = 1 := by
  simp [v333374]

private lemma w189777 {u v : List (Fin d)} (h : v035323 (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma w347707 (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma w508620 (n : ℕ) : v035323 (List.finRange n) :=
  (w347707 n).imp fun a b h hab => by subst hab; omega

private lemma w775762 (n : ℕ) : v394181 (d := n) Finset.univ = v333374 (List.finRange n) := by
  simp [v394181]

private lemma w718231 (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma w443067 (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem w237833 : w523266 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, w714237⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [w714237 u v w hl hl' hvw]
    refine w363341 _ _ _ (w189777 hl)
      (w189777 hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases w573381 : v = []
      · subst w573381
        exact hg (by simp [w215962])
      · exact hh (by simp [hcon w573381, w215962])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [w775762] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have w418967 := w508620 (d + 2)
    rw [huv] at w418967 hgd ⊢
    rw [w714237 u v w w418967 hl hvw]
    have hsucc := w347707 (d + 2)
    rw [huv] at hsucc
    have w875988 := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, w718231]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := w189777 hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, w163327, w944047, w846626,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine w496817 _ _ a (fun c hc => w875988 c hc a rfl) ?_ (hvw a rfl)
        (w189777 hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := w443067 (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [w215962])

end w439130.w705092.Order
