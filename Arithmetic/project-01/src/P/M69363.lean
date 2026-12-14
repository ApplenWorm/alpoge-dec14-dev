import P.M99403

set_option autoImplicit false

open MvPolynomial

namespace w341306.w618655
namespace w790561

variable {ι L : Type} [Fintype ι] [Field L]

theorem w102210 {b : ℕ} (y : ι → L) (a : (Fin b → Option ι) → ℤ) :
    aeval y (v116123 a) = ∑ u, (a u : L) * ∏ j, (u j).elim 1 y := by
  unfold v116123
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_prod, aeval_C, eq_intCast]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases u j <;> simp

theorem w068689 {b : ℕ} (w : AbsoluteValue L ℝ) (y : ι → L) (hy : ∀ i, w (y i) ≤ 1) (u : Fin b → Option ι) :
    w (∏ j, (u j).elim 1 y) ≤ 1 := by
  refine Finset.prod_induction _ (fun x => w x ≤ 1)
    (fun _ _ ha hb => by rw [map_mul]; exact mul_le_one₀ ha (w.nonneg _) hb) (by simp) fun j _ => ?_
  cases u j with
  | none => simp
  | some i => exact hy i

theorem v339440 (w : AbsoluteValue L ℝ) (n : ℕ) : w (n : L) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (by rw [map_one]; linarith)

theorem w265827 (w : AbsoluteValue L ℝ) (a : ℤ) : w (a : L) = w (a.natAbs : L) := by
  rcases Int.natAbs_eq a with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, w.map_neg]

theorem w448604 {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℕ) : w (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hw _ _).trans (max_le ih (by rw [map_one]))

theorem w683032 {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α) (f : α → L) {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ a, w (f a) ≤ t) : w (∑ a ∈ s, f a) ≤ t :=
  Finset.sum_induction f (fun x => w x ≤ t) (fun _ _ ha hb => (hw _ _).trans (max_le ha hb))
    (by simpa using ht) fun a _ => hf a

theorem w137097 {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α) (f : α → L) {t : ℝ}
    (ht : 0 < t) (hf : ∀ a, w (f a) < t) : w (∑ a ∈ s, f a) < t :=
  Finset.sum_induction f (fun x => w x < t) (fun _ _ ha hb => (hw _ _).trans_lt (max_lt ha hb))
    (by simpa using ht) fun a _ => hf a

theorem w439618 {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {b : ℕ} {y : ι → L} (hy : ∀ i, w (y i) ≤ 1)
    {t : L} (ht : Val b y t) : w t ≤ 1 := by
  obtain ⟨P, ⟨a, -, rfl⟩, rfl⟩ := ht
  rw [w102210]
  refine w683032 hw _ _ zero_le_one fun u => ?_
  rw [map_mul, w265827]
  exact mul_le_one₀ (w448604 hw _) (w.nonneg _) (w068689 w y hy u)

theorem v570682 (w : AbsoluteValue L ℝ) {b : ℕ} {y : ι → L} (hy : ∀ i, w (y i) ≤ 1)
    {t : L} (ht : Val b y t) : w t ≤ b * (Fintype.card ι + 1) ^ b := by
  classical
  obtain ⟨P, ⟨a, ha, rfl⟩, rfl⟩ := ht
  rw [w102210]
  refine (w.sum_le _ _).trans ?_
  have h1 : ∀ u ∈ (Finset.univ : Finset (Fin b → Option ι)), w ((a u : L) * ∏ j, (u j).elim 1 y) ≤ (b : ℝ) := by
    intro u _
    rw [map_mul, w265827]
    have h2 : w ((a u).natAbs : L) ≤ (b : ℝ) := (v339440 w _).trans (by exact_mod_cast ha u)
    exact (mul_le_of_le_one_right (w.nonneg _) (w068689 w y hy u)).trans h2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {κ : Type} {b c : ℕ} {y : ι → L} {h h' : Fin c → κ → L} {w : AbsoluteValue L ℝ}

theorem w795758 (hy : ∀ i, w (y i) ≤ 1) {s s' : Fin c → L} (hs : ∀ j, w (s j) ≤ 1) (hs' : ∀ j, w (s' j) ≤ 1) :
    ∀ i, w (Sum.elim y (Sum.elim s s') i) ≤ 1 := by
  rintro (i | j | j)
  · exact hy i
  · exact hs j
  · exact hs' j

theorem w463518 [CharZero L] (hc : w310941 b y h h') (hy : ∀ i, w (y i) ≤ 1) (hw : IsNonarchimedean w) :
    ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k) := by
  by_contra hn
  have hn' : ∀ j, ∃ k, w (h' j k) ≤ 1 ∧ w (h j k) < w (b.factorial : L) := fun j => by
    by_contra h2
    exact hn ⟨j, fun k hk => not_lt.1 fun h3 => h2 ⟨k, hk, h3⟩⟩
  choose k w578897 w053627 using hn'
  obtain ⟨N, w285842, hN, Q, hQ, hsum⟩ := hc k
  have hpos : 0 < w (b.factorial : L) := w.pos (Nat.cast_ne_zero.2 b.factorial_ne_zero)
  have hz := w795758 hy (s := fun j => h j (k j)) (s' := fun j => h' j (k j))
    (fun j => (w053627 j).le.trans (w448604 hw _)) w578897
  have h1 : w (N : L) < w (b.factorial : L) := by
    rw [hsum]
    refine w137097 hw _ _ hpos fun j => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.nonneg _) (w439618 hw hz (hQ j))).trans_lt (w053627 j)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hN w285842
  have h2 : w (b.factorial : L) ≤ w (N : L) := by
    rw [hm, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (w448604 hw _)
  exact absurd h1 (not_lt.2 h2)

theorem w531892 (hc : w310941 b y h h') (hy : ∀ i, w (y i) ≤ 1) (hw : ∀ N : ℕ, 0 < N → 1 ≤ w N) :
    ∃ j, ∀ k, w (h' j k) ≤ 1 → 1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k) := by
  by_contra hn
  have hn' : ∀ j, ∃ k, w (h' j k) ≤ 1 ∧
      ((c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) : ℝ) * w (h j k) < 1 := fun j => by
    by_contra h2
    exact hn ⟨j, fun k hk => not_lt.1 fun h3 => h2 ⟨k, hk, h3⟩⟩
  choose k w578897 w053627 using hn'
  obtain ⟨N, -, hN, Q, hQ, hsum⟩ := hc k
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = b * (Fintype.card ι + 2 * c + 1) ^ b := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hM : ((c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) : ℝ) = c * B + 1 := by
    rw [hB]; push_cast; ring
  have hc0 : (0 : ℝ) ≤ c * B := mul_nonneg (Nat.cast_nonneg c) hB0
  simp only [hM] at w053627
  have hz := w795758 hy (s := fun j => h j (k j)) (s' := fun j => h' j (k j))
    (fun j => by
      have h3 := w053627 j
      have h4 := mul_nonneg hc0 (w.nonneg (h j (k j)))
      show w (h j (k j)) ≤ 1
      nlinarith) w578897
  have w290141 : ∀ j, w (Q j) ≤ B := fun j => by
    refine (v570682 w hz (hQ j)).trans (le_of_eq ?_)
    rw [hB, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have h1 : (c * B + 1) * w (N : L) ≤ c * B := by
    rw [hsum]
    refine (mul_le_mul_of_nonneg_left (w.sum_le _ _) (by linarith)).trans ?_
    rw [Finset.mul_sum]
    have h5 : ∀ j ∈ (Finset.univ : Finset (Fin c)), (c * B + 1) * w (h j (k j) * Q j) ≤ B := by
      intro j _
      rw [map_mul, ← mul_assoc]
      exact (mul_le_of_le_one_left (w.nonneg _) (w053627 j).le).trans (w290141 j)
    refine (Finset.sum_le_card_nsmul _ _ _ h5).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := hw N hN
  nlinarith

theorem sound (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
    (w : AbsoluteValue L ℝ) (hc : w310941 b y h h') (hy : ∀ i, w (y i) ≤ 1) :
    (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k)) :=
  ⟨w463518 hc hy, w531892 hc hy⟩

end w790561
end w341306.w618655
