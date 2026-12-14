import P.M40020

namespace w439130.w705092.Order

variable {d : ℕ}

private lemma w196855 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma w224099 (x : Fin d) (g : v895175 d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, w196855, one_mul]

private lemma w215962 : v333374 ([] : List (Fin d)) = 1 := by simp [v333374]

private lemma w121886 (x : Fin d) (l : List (Fin d)) : v333374 (x :: l) = gen x * v333374 l := by
  simp [v333374]

private lemma w778200 (l m : List (Fin d)) : v333374 (l ++ m) = v333374 l * v333374 m := by
  simp [v333374]

private lemma w647269 (x : Fin d) (l : List (Fin d)) :
    w694462 (x :: l) = v791119 (some x) l.head? + w694462 l := by
  cases l <;> rfl

private lemma w878476 (x y : Fin d) : v791119 (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma w057543 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    v791119 (some x) (some y) = v791119 (some x) (some z) := by
  have w322756 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have w291390 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [w878476] <;>
    split_ifs <;> omega

private lemma w665769 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    v791119 (some y) (some x) = v791119 (some z) (some x) := by
  have w322756 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have w291390 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [w878476] <;>
    split_ifs <;> omega

private lemma w496403 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    v791119 (some x) (some y) + v791119 (some y) (some z) = v791119 (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [w878476] <;> split_ifs <;> omega

private lemma w951491 {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma w456070 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), v035323 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      w694462 (x :: B) = v791119 (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [w694462, w878476]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := w456070 hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show w694462 (x :: y :: B) = v791119 (some x) (some y) + w694462 (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact w496403 hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma w461658 {a b : Fin d} {φ : MulAut (v895175 d)} (hφ : w151472 a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, w196855, mul_one]
  · rw [hφ.2.2.1]

private lemma w051451 {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, w196855, w224099, mul_one]

private lemma w024351 {a b : Fin d} {φ : MulAut (v895175 d)} (hφ : w151472 a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), v035323 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (v333374 (x :: B)) = gen b * gen a * v333374 (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (v333374 (x :: B)) = v333374 (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [w121886, w215962, mul_one]
    exact w461658 hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := w024351 hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have w382367 := hx y (by simp)
    have w053886 := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [w121886, map_mul, ih.2 hzy, w461658 hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := w951491 hxab w382367 w053886 hzx hr'.1
      rw [w121886, map_mul, ih.1 hzy, w461658 hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * v333374 (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * v333374 (y :: B) := by simp only [mul_assoc]
        _ = gen x * v333374 (y :: B) := by rw [w051451 x hxab]

private lemma w860703 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (v895175 d)}
    (hφ : w151472 a b φ) (x : Fin d) (B : List (Fin d)) (hr : v035323 (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, v035323 (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ v333374 (c :: C) = φ (v333374 (x :: B)) ∧
      w694462 (c :: C) = w694462 (x :: B) := by
  have w713276 : a ≠ b := fun h => by rw [h] at hab; omega
  have w402477 := w024351 hφ B x hr hx
  have w371273 := w456070 hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [w121886, w121886, w215962, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) w713276.symm
        · have w240091 := List.isChain_cons_cons.mp hr'.2
          have w669210 : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases w669210 w (by simp) with h | h
            · exact h
            · exact absurd h.symm w240091.1
          refine ⟨w, D, w240091.2, w669210, ?_, ?_⟩
          · rw [w402477.1 hzx]
            simp only [w121886, mul_assoc, w224099]
          · rw [w456070 hab D w w240091.2 w669210, w371273, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨w713276.symm, List.isChain_cons_cons.mpr ⟨w713276, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [w402477.1 hzx, w121886, w121886, mul_assoc]
      · have hB' : v035323 (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨w713276.symm, List.isChain_cons_cons.mpr ⟨w713276, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [w456070 hab (a :: x :: B) x hB' hab', w371273, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (w402477.2 hzx).symm, rfl⟩

private lemma w099191 (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := w099191 a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma w710865 (hB : v782116) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (v895175 d)} (hφ : w151472 a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → v035323 l → ∃ l', v035323 l' ∧ v333374 l' = φ (v333374 l) ∧
      w694462 l' = w694462 l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [w215962], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl w418967
    obtain ⟨B, m, rfl, w953114, hm⟩ := w099191 a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [w215962], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have w532387 : v035323 (x :: m) := w418967
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, w660186⟩ := ih m hlen (List.isChain_cons.mp w532387).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases w371883 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp w371883)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', w463180⟩ := w660186 w w371883 hw
              rw [hy'] at hy
              have w315725 : y' = y := Option.some.inj hy
              rw [← w315725]
              rintro rfl
              rcases w463180 with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w w371883 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp w532387).1 w w371883
        have w424931 : v791119 (some x) m'.head? = v791119 (some x) m.head? := by
          rcases w371883 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp w371883)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', w463180⟩ := w660186 w w371883 hw
              rw [hy']
              exact w057543 hab hx.1 hx.2 w463180 hw
            · push Not at hw
              rw [hout w w371883 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, w121886, w121886, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [w647269, w647269, w424931, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy w382367
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd w382367 (by push Not; exact hx)
    · have w532387 := List.isChain_append.mp w418967
      obtain ⟨w294697, hrm, -⟩ := w532387
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases w371883 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp w371883)]
          rfl
        · have hw := hm w w371883
          push Not at hw
          exact hout w w371883 hw.1 hw.2
      obtain ⟨c, C, w045884, w205738, w932404, w763924⟩ := w860703 hab hφ x B w294697 w953114
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          v791119 (some p) m.head? = v791119 (some q) m.head? := by
        intro p q hp hq
        rcases w371883 : m.head? with _ | w
        · rfl
        · have hw := hm w w371883
          push Not at hw
          exact w665769 hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨w045884, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := w205738 p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [w778200, w778200, map_mul, w932404, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, w763924, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (w205738 _ (List.getLast_mem _)) (w953114 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases w953114 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, w205738 c (by simp)⟩

theorem w941947 : w869243 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := w710865 hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end w439130.w705092.Order
