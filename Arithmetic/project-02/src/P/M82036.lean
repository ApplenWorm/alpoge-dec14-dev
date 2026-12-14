import P.M72197
import P.M26258

namespace w439130.w705092.v256363
open w439130.w705092.Order w439130.w705092.v256363.w978615

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma w467591 {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.v895175 (d + 2))}
    (hφ : w670651 col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (v333374 l) = (v394181 (v108763 col a) ^ m)⁻¹ * v333374 l * v394181 (v108763 col a) ^ m := by
  induction l with
  | nil => simp [v333374]
  | cons i l ih =>
    have hb : v108763 col i = v108763 col a := by
      unfold v108763
      rw [hl i (by simp)]
    have hw : v333374 (i :: l) = gen i * v333374 l := by simp [v333374]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma w366363 {e : Sym2 V} {v : V} (h : v ∉ e) : v388146 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma w417846 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.v895175 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : w670651 col m φ)
    (v : V) (i : Fin (d + 2)) : v380217 ε v (φ (gen i)) = v388146 (ε i) v := by
  rw [hφ i, w535778 hW ε, w535778 hW ε, w151490 hW ε m hm, w736733 hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma w729157 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.v895175 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : w670651 col m φ)
    (v : V) (i : Fin (d + 2)) (w573381 : v ∉ ε i) : v809484 ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [w573381, ↓reduceIte, w366363 w573381] at hg
  have h1 := w109467 hW ε v (v394181 (v108763 col i) ^ m)⁻¹ (v394181 (v108763 col i) ^ m)
  rw [inv_mul_cancel, w329541 hW ε, w151490 hW ε m hm] at h1
  rw [hφ i, w109467 hW ε, w109467 hW ε, w535778 hW ε, w151490 hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma w312721 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.v895175 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : w670651 col m φ)
    (v : V) (l : List (Fin (d + 2))) : v380217 ε v (φ (v333374 l)) = (w649264 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [v333374, w649264, w883942 hW ε]
  | cons i l ih =>
    have hw : v333374 (i :: l) = gen i * v333374 l := by simp [v333374]
    rw [hw, map_mul, w535778 hW ε, w417846 hW ε hm hφ, ih]
    by_cases w573381 : v ∈ ε i
    · simp [w649264, w573381]
    · simp [w649264, w573381, w366363 w573381]

private lemma w223914 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.v895175 (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : w670651 col m φ) (v : V) (l : List (Fin (d + 2))) :
    v809484 ε v (φ (v333374 l)) = v809484 ε v (φ (v333374 (w649264 ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), v333374 (i :: l') = gen i * v333374 l' := fun l' => by simp [v333374]
    rw [hw, map_mul, w109467 hW ε, w417846 hW ε hm hφ, ih]
    by_cases w573381 : v ∈ ε i
    · simp only [w649264, w573381, ↓reduceIte]
      rw [hw, map_mul, w109467 hW ε, w417846 hW ε hm hφ]
    · simp only [w649264, w573381, ↓reduceIte]
      rw [w729157 hW ε hm hφ v i w573381, one_mul, w366363 w573381]

private lemma w753337 (hN : v092584) (g : Order.v895175 (d + 2)) : v035323 (w086941 g) ∧ v333374 (w086941 g) = g :=
  Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = g) (hN _ g).exists

private lemma w743677 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : v791119 (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [v791119]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma w163327 (y : Option (Fin (d + 2))) : v791119 none y = 0 := rfl

private lemma w944047 (x : Option (Fin (d + 2))) : v791119 x none = 0 := by
  cases x <;> rfl

private lemma w871749 : v333374 ([] : List (Fin (d + 2))) = 1 := by simp [v333374]

private lemma w977582 (l₁ l₂ : List (Fin (d + 2))) : v333374 (l₁ ++ l₂) = v333374 l₁ * v333374 l₂ := by
  simp [v333374]

private lemma w826276 : v035323 ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma w864287 (hN : v092584) {l : List (Fin (d + 2))} (hl : v035323 l) : w086941 (v333374 l) = l :=
  (hN _ (v333374 l)).unique (w753337 hN (v333374 l)) ⟨hl, rfl⟩

private lemma w123961 (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → v333374 l ∈ v121055 S
  | [], _ => by rw [w871749]; exact one_mem _
  | i :: l, h => by
    have : v333374 (i :: l) = gen i * v333374 l := by simp [v333374]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (w123961 S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma w792095 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    w649264 ε v (l₁ ++ l₂) =
      ((w649264 ε (w649264 ε v l₁).1 l₂).1, (w649264 ε v l₁).2 ++ (w649264 ε (w649264 ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [w649264]
  | cons i l ih =>
    simp only [List.cons_append, w649264]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma w100288 (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (w649264 ε v l).2 l
  | [], v => by simp [w649264]
  | i :: l, v => by
    simp only [w649264]
    split_ifs
    · exact (w100288 ε l _).cons_cons i
    · exact (w100288 ε l _).cons i

omit [Fintype V] in
private lemma w646352 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (w649264 ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (w649264 ε v l₁).2 = l₁ ∧ (w649264 ε (w649264 ε v l₁).1 l₂).2 = l₂ := by
  rw [w792095] at h
  dsimp only at h
  have s₁ := (w100288 ε l₁ v).length_le
  have s₂ := (w100288 ε l₂ (w649264 ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (w649264 ε v l₁).2.length = l₁.length := by omega
  exact ⟨(w100288 ε l₁ v).eq_of_length e₁,
    (w100288 ε l₂ _).eq_of_length (by omega)⟩

private lemma w860077 {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact w860077 p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma w591280 (hB : v782116) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : v035323 (p ++ X)) (hY : v035323 (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    w939607 w077945 (v333374 (p ++ X)) (v333374 (p ++ Y)) = w939607 w077945 (v333374 X) (v333374 Y) := by
  obtain ⟨s, x', y', rfl, rfl, w713276⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) w713276,
    F s x' y' hX.right_of_append hY.right_of_append w713276]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, w163327, w163327]
    rcases hl : p.getLast? with _ | l
    · rw [w163327, w163327]
    · have w246520 : col l ≠ col x := hp l hl
      have w331628 : col l ≠ col y := by rw [← hxy]; exact w246520
      have e : v791119 (some l) (some x) = v791119 (some l) (some y) := by
        rw [w743677 hcol w246520, w743677 hcol w331628, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma w391221 (hB : v782116) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (w611673 : v035323 (A ++ X)) (w166854 : v035323 (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (w346887 : A ≠ []) (w068587 : B ≠ []) (hAB : A ≠ B) :
    w939607 w077945 (v333374 (A ++ X)) (v333374 (B ++ Y)) = w939607 w077945 (v333374 A) (v333374 B) := by
  obtain ⟨s, x', y', rfl, rfl, w713276⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) w346887
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have w051119 := hB' b (by simp)
    have G := F s [] (b :: y'') w611673.left_of_append w166854.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using w611673) (by simpa [List.append_assoc] using w166854)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx w051119)
    rw [List.append_nil] at G w611673 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, w163327, w944047]
    rcases hxh : X.head? with _ | x
    · rw [w163327, w944047]
    · have hxk := hX x hxh
      have e : v791119 (some l) (some x) + v791119 (some x) (some b) = 0 := by
        rw [w743677 hcol (by omega : col l ≠ col x), w743677 hcol (by omega : col x ≠ col b),
          hlk, w051119, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) w068587
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] w611673.left_of_append w166854.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using w611673) (by simpa using w166854)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G w166854 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, w944047]
    rcases hyh : Y.head? with _ | y
    · rw [w944047, w944047]
    · have hyk := hY y hyh
      have e : v791119 (some a) (some y) = v791119 (some l) (some y) := by
        rw [w743677 hcol (by omega : col a ≠ col y), w743677 hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using w611673)
        (by simpa [List.append_assoc] using w166854) (by simpa using w713276),
      F s (a :: x'') (b :: y'') w611673.left_of_append w166854.left_of_append (by simpa using w713276)]
    simp

private lemma w557654 (hN : v092584) (hB : v782116) (hC : v635669) (hW : w014962) (w436837 : v887503)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.v895175 (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : w670651 col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → v035323 K → (w649264 ε v K).2 = K →
      (v809484 ε v (φ (v333374 K)) = v333374 K ∨ w939607 w077945 (v333374 K) (v809484 ε v (φ (v333374 K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (w086941 (v809484 ε v (φ (v333374 K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [w871749, map_one, w329541 hW]
  | succ n ih =>
    intro K v hlen w418967 w847363
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [w871749, map_one, w329541 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with w836095
    set S := v108763 col a with hS
    have w880507 : a :: K' = r ++ X := by simp [r, X]
    have w413028 : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have w989372 : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, v108763, w413028 i hi]
    have w079730 : r ≠ [] := List.cons_ne_nil _ _
    have w398438 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using w860077 p K' x hx
    have w511152 : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [w880507] at w418967 w847363 ⊢
    have w499918 : v035323 r := w418967.left_of_append
    have w051471 : v035323 X := w418967.right_of_append
    obtain ⟨w620244, w816259⟩ := w646352 ε r X v w847363
    set u₁ := (w649264 ε v r).1 with hu₁
    have w909739 : v809484 ε v (v333374 r) = v333374 r := by
      rw [((hW d V ε v).1 r).2, w620244]
    set c := v394181 S ^ m with hc
    have w895881 : φ (v333374 r) = c⁻¹ * v333374 r * c := w467591 hφ a r w413028
    have hsplit : v809484 ε v (φ (v333374 (r ++ X))) = v809484 ε v (c⁻¹ * v333374 r * c) * v809484 ε u₁ (φ (v333374 X)) := by
      rw [w977582, map_mul, w109467 hW, w312721 hW ε hm hφ, w895881]
    have hr_sub : v333374 r ∈ v121055 S := w123961 S r w989372
    have w126738 := w966122 hC hW w436837 ε m hm S v (v333374 r) hr_sub
    rw [w909739] at w126738
    set R' := v809484 ε v (c⁻¹ * v333374 r * c) with hR'
    have w375286 : c⁻¹ * v333374 r * c ∈ v121055 S :=
      mul_mem (mul_mem (inv_mem (pow_mem (w481939 S) m)) hr_sub) (pow_mem (w481939 S) m)
    have w772292 : R' ∈ v121055 S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S w375286).1
    have w689171 : ∀ i ∈ w086941 R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S w772292).2
    have w625046 : ∀ i ∈ w086941 R', col i = col a := fun i hi => by
      simpa [S, v108763] using w689171 i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ w511152 w051471 w816259
    set Y' := v809484 ε u₁ (φ (v333374 X)) with hY'
    have w428503 := w753337 hN R'
    have w107008 := w753337 hN Y'
    have w838031 : v333374 r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.v895175 (d + 2))).unique ⟨w499918, h⟩ ⟨w826276, w871749⟩
      exact w079730 this
    have w386116 : R' ≠ 1 := by
      rcases w126738 with h | h
      · rw [h]; exact w838031
      · exact (w722404 hC _ _ h).2
    have w843905 : w086941 R' ≠ [] := by
      intro h
      apply w386116
      rw [← w428503.2, h, w871749]
    have w331194 : ∀ y ∈ (w086941 Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have w722820 : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, w871749]
          · rw [hXe, w871749] at h
            exact absurd rfl (w722404 hC _ _ h).1
        rw [w722820, show (1 : Order.v895175 (d + 2)) = v333374 [] from w871749.symm, w864287 hN w826276] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact w398438 x (by rw [hXe]; rfl)
    have w944413 : v035323 (w086941 R' ++ w086941 Y') := by
      refine List.IsChain.append w428503.1 w107008.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact w331194 x hy (w625046 x (List.mem_of_getLast? hx))
    have hnew : v809484 ε v (φ (v333374 (r ++ X))) = v333374 (w086941 R' ++ w086941 Y') := by
      rw [hsplit, w977582, w428503.2, w107008.2]
    rw [hnew, w864287 hN w944413]
    refine ⟨?_, ?_⟩
    · rcases w126738 with h | h
      · have w599816 : w086941 R' = r := by rw [h, w864287 hN w499918]
        rw [w599816]
        rcases IH1 with h' | h'
        · left
          rw [h', w864287 hN w051471]
        · right
          have w822548 : X ≠ [] := by
            intro w966046
            rw [w966046, w871749] at         h'
            exact (w722404                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil w822548
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [w591280 hB hcol                r X (w086941 Y') w418967 (by rw [← w599816]; exact w944413) x b
            (by rw [hXe]; rfl) hb hbx.symm,  w107008.2]
          · exact h'
          · intro l hl
            rw [w413028 l (List.mem_of_getLast? hl)]
            exact fun e => w398438 x         (by rw [hXe]; rfl) e.symm
      · right
        have w713276 : r ≠ w086941 R' := by
          intro e
          rw [← w428503.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [w939607, inv_mul_cancel] at h
          omega
        rw [w391221 hB hcol r (w086941 R') X (w086941 Y') (col a) w418967 w944413 w413028 w625046 w398438
          w331194 w079730 w843905 w713276, w428503.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil w843905
      refine ⟨b, by rw [hb]; rfl, w625046 b (by rw [hb]; simp)⟩


theorem w093041 : w387255 := by
  intro hN hB hC hW w436837 d V _ _ ε m col φ hm hcol hφ v g
  have hK := w753337 hN (v809484 ε v g)
  have w847363 : (w649264 ε v (w086941 (v809484 ε v g))).2 = w086941 (v809484 ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : v809484 ε v (φ g) = v809484 ε v (φ (v333374 (w086941 (v809484 ε v g)))) := by
    conv_lhs => rw [← (w753337 hN g).2]
    rw [w223914 hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (w086941 g)).2, (w753337 hN g).2]
  have key := (w557654 hN hB hC hW w436837 ε hm hcol hφ _ _ v le_rfl hK.1 w847363).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := w722404 hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end w439130.w705092.v256363
