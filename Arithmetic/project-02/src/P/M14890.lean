import P.M40020

namespace w439130.w705092.Order

private def w891561 (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma w924295 (d k : ℕ) : (w891561 d k).val = k % (d + 2) := rfl

private def w177657 (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => w891561 d k

private lemma w778200 {d : ℕ} (l l' : List (Fin d)) : v333374 (l ++ l') = v333374 l * v333374 l' := by
  simp [v333374]

private lemma w394143 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma w686719 (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma w226657 (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma w174519 (d j : ℕ) : (w177657 d (j + 1)).getLast? = some (w891561 d j) := by
  simp [w177657, List.range_succ]

private lemma w741558 (d n : ℕ) : v035323 (w177657 d n) := by
  induction n with
  | zero => simp [w177657, v035323]
  | succ n ih =>
    have h : w177657 d (n + 1) = w177657 d n ++ [w891561 d n] := by simp [w177657, List.range_succ]
    rw [v035323, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [w177657] at hx
    · rw [w174519] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [w924295, w924295] at this
      rcases w686719 (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma w619542 (d q : ℕ) :
    v333374 (w177657 d ((d + 2) * q)) = v394181 (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [w177657, v333374]
  | succ q ih =>
    have h : w177657 d ((d + 2) * (q + 1)) = w177657 d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, w177657, List.range_add, List.map_append, ← w177657, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, w924295]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, w778200, ih, pow_succ]
    simp [v394181]

private lemma w959111 (d j k : ℕ) (h : j < k) :
    ∃ w433116, w177657 d k = w177657 d j ++ w891561 d j :: w433116 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => w891561 d (j + (i + 1)), ?_⟩
  simp [w177657, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma w837525 {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma w916671 {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), v035323 x → v035323 y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ v035323 (x₁ ++ y₂) ∧
      v333374 (x₁ ++ y₂) = v333374 x * v333374 y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [v333374]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : v035323 y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : v035323 x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, w778200, show a :: y = [a] ++ y from rfl, w778200]
      simp only [v333374, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), w394143, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [w778200]⟩
      rw [v035323, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v w573381 w713276
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at w573381
      subst w573381 w713276
      exact hl hu

private lemma w760465 {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ w891561 d j)
    (hr : ∀ a, (w177657 d j).getLast? = some a → e ≠ a) :
    v791119 (w177657 d j).getLast? (some (w891561 d j)) + v791119 (some (w891561 d j)) (some e) -
      v791119 (w177657 d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, w924295]))
    simp only [w177657, List.range_zero, List.map_nil, List.getLast?_nil, v791119, w924295, Nat.zero_mod, w226657]
    split_ifs <;> omega
  · rw [w174519]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (w174519 d i) (Fin.ext (by simp [h, w924295]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, w924295]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [v791119, w924295, w226657]
    rcases w686719 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma w088521 {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    v791119 (w177657 d k).getLast? (some (w891561 d k)) + v791119 (some (w891561 d k)) none -
      v791119 (w177657 d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [w174519]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [v791119, w924295, w226657]
  rcases w686719 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem w290842 : w878270 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, w574403⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, w418967, hw⟩ := w916671 p (w177657 d ((d + 2) * n)) (w741558 d _) hp
  rw [← w619542, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [w177657] at this
    omega
  have hk : x₁ = w177657 d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [w177657, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases w837525 (fun k => w891561 d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, w815056⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = w177657 d m.length at hA
    rw [w815056] at hA
    subst hA
    have w794563 : (w177657 d k).length = k := by simp [w177657]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [w619542]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨w433116, w220781⟩ := w959111 d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = w177657 d k ++ w891561 d k :: (w433116 ++ y₂) := by
        rw [hk, w220781]; simp
      have w952551 := w574403 (w177657 d k) (w891561 d k :: (w433116 ++ y₂)) [] (hsplit ▸ w418967) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at w952551
      rw [hsplit, w952551]
      exact w088521 _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = w177657 d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [w177657] at this
      omega
    obtain ⟨w433116, w220781⟩ := w959111 d j x₁.length hj
    have hsplit : x₁ ++ y₂ = w177657 d j ++ w891561 d j :: (w433116 ++ y₂) := by
      rw [hk, w220781]; simp
    have hr : ∀ a, (w177657 d j).getLast? = some a → e ≠ a := by
      intro a ha w284325
      have := (List.isChain_append.1 (hm' ▸ hm : v035323 (w177657 d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this w284325.symm
    rw [hsplit, hm', w574403 _ _ _ (hsplit ▸ w418967) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact w760465 j e he hr

end w439130.w705092.Order
