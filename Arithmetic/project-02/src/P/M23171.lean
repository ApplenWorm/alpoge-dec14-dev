import P.M72197

open w439130.w705092.Order

namespace w439130.w705092.v256363

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma w100288 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (w649264 ε v l).2.Sublist l
  | _, [] => by simp [w649264]
  | v, i :: l => by
    unfold w649264
    split_ifs
    · exact (w100288 ε _ l).cons_cons i
    · exact (w100288 ε v l).cons i

private lemma w792095 (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    w649264 ε v (u ++ w) = ((w649264 ε (w649264 ε v u).1 w).1, (w649264 ε v u).2 ++ (w649264 ε (w649264 ε v u).1 w).2)
  | _, [], _ => by simp [w649264]
  | v, i :: u, w => by
    simp only [List.cons_append, w649264]
    split_ifs <;> simp [w792095 ε _ u w]

private lemma w746345 (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (w649264 ε v (u ++ c :: w)).2 = u ++ c :: w) : (w649264 ε v u).1 ∈ ε c := by
  rw [w792095] at h
  have h1 := (w100288 ε v u).length_le
  have h2 := (w100288 ε (w649264 ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (w649264 ε (w649264 ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (w100288 ε (w649264 ε v u).1 w).length_le
  simp only [w649264, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma w884738 (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u w433116 : List (Fin d)), (w649264 ε v L).2 = u ++ w433116 → ∀ j ∈ L, (w649264 ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, w433116.head? = some b ∧ b ≤ j
  | [], _, v, u, w433116, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, w433116, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (w649264 ε w L).2, i < a := fun w a ha => hL.1 a ((w100288 ε w L).subset ha)
    by_cases w573381 : v ∈ ε i
    · simp only [w649264, w573381, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (w649264 ε (v388146 (ε i) v) u').1 ∈ ε j := by simpa [w649264, w573381] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (w649264 ε (v388146 (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine w884738 ε L hL.2 _ u' w433116 hK j hj hx' ?_
          intro a w824370
          rcases u' with _ | ⟨b, u''⟩
          · simp at w824370
          · exact ha a (by rw [List.getLast?_cons_cons]; exact w824370)
    · simp only [w649264, w573381, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact w573381 (by simpa [w649264] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (w649264 ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact w884738 ε L hL.2 v u w433116 hK j hj hx ha

private lemma w087489 {a b : Fin d} (h : a < b) : v791119 (some a) (some b) = 1 := by
  simp only [v791119]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma w711726 {a b : Fin d} (h : b < a) : v791119 (some a) (some b) = -1 := by
  simp only [v791119]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem w056335 : w619768 := by
  intro hNF w816854 hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, w503436, w349498⟩ := w816854 (d + 2)
  have w068228 : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (w649264 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    w068228.sublist (w100288 ε v _)
  have hδ : v809484 ε v (v394181 S) = v333374 (w649264 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : v035323 (w086941 (v809484 ε v h)) ∧ v333374 (w086941 (v809484 ε v h)) = v809484 ε v h := by
    unfold w086941
    exact Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = v809484 ε v h) (hNF _ _).exists
  have w028350 := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ w086941 (v809484 ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (v809484 ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', w713276⟩ := w503436 (w649264 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (w086941 (v809484 ε v h))
  rw [hδ, ← hr.2, hK, hr', w349498 u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) w713276]
  have w148998 := w884738 ε _ w068228 v u v' hK
  have w472461 : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [w087489 (w472461 a (by simp [hu]) b rfl)]
        simp [v791119]
  · have hx : (w649264 ε v u).1 ∈ ε c := w746345 ε v u w'' c (by rw [← hr']; exact w028350)
    have w916902 : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => w713276 b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, w445363⟩ := w148998 c w916902 hx (by simp [hu])
      rw [hb, List.head?_cons, w087489 (lt_of_le_of_ne w445363 (hbc b hb))]
      simp [v791119]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : v035323 (u ++ c :: w''))
        rw [v035323, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, w445363⟩ := w148998 c w916902 hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, w087489 (w472461 a (by simp [hu]) b (by simp [hb])),
          w087489 (lt_of_le_of_ne w445363 (hbc b hb)), w087489 hlt]
        norm_num
      · rcases w573381 : v'.head? with _ | b
        · rw [List.head?_cons, w711726 hlt]
          simp [v791119]
        · have hab := w472461 a (by simp [hu]) b (by simp [w573381])
          rw [List.head?_cons, w087489 hab, w711726 (hlt.trans hab), w711726 hlt]
          norm_num

end w439130.w705092.v256363
