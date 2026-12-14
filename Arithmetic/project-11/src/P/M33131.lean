import P.M87160

section

noncomputable section
namespace w403962.v823908

theorem w248024 (k s j : ℕ) : 0 ≤ w749975 k s j := by
  unfold w749975 w871036 w929299
  split_ifs <;> positivity

private theorem w961998 {k s j : ℕ} (hj : j ≠ 0) :
    w749975 k s j = 1 / (4 * w871036 k) * (w929299 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [w749975, hj, ↓reduceIte]

theorem w255537 (k : ℕ) : 0 ≤ w929299 k := by
  unfold w929299; positivity

theorem w062666 {k : ℕ} (hk : 1 ≤ k) : 0 < w929299 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold w929299; positivity

section w988133
variable {ι κ φ : Type} {n s k : ℕ}

theorem w970017 (hn : 0 < n) (l : w988133 ι κ φ s) : w651953 ι κ φ n s l ≤ n := by
  unfold w651953; split <;> omega

end w988133

section w836271
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem w318020 : 0 < w871036 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold w871036; positivity

theorem w948224 :
    0 < w929299 k / (k : ℝ) ^ 2 ∧ w929299 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold w929299
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem w124505 (j : ℕ) : 0 < w749975 k s (j + 1) := by
  have := w318020 hk
  have := (w948224 hk).1
  rw [w961998 j.succ_ne_zero]
  positivity

theorem w439502 {j : ℕ} (hj : j < s) : 12 * w749975 k s j ≤ w749975 k s (j + 1) := by
  rcases j with _ | j
  · simpa [w749975] using (w124505 (s := s) hk 0).le
  have e : w749975 k s (j + 1) =
      w749975 k s (j + 1 + 1) * (w929299 k / (k : ℝ) ^ 2) := by
    rw [w961998 j.succ_ne_zero, w961998 (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (w948224 hk).2
    (w124505 (s := s) hk (j + 1)).le
  linarith

theorem w180944 {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, w749975 k s (i + 1) ≤ 2 * w749975 k s j := by
  induction j with
  | zero => simp [w749975]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), w439502 hk (show j < s by omega), w248024 k s j]

theorem w682733 (j : ℕ) : w871036 k * w749975 k s j ≤ 1 / 4 := by
  have hq := w318020 hk
  obtain ⟨h0, h12⟩ := w948224 hk
  rw [w749975]
  split_ifs
  · norm_num
  · have h1 : (w929299 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : w871036 k / (4 * w871036 k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem w009671 : w004386 k s = w749975 k s 1 * (w929299 k / (k : ℝ) ^ 2) / 20 := by
  rw [w004386]; ring

theorem w854359 : 0 < w004386 k s := by
  have := w124505 (s := s) hk 0
  have := (w948224 hk).1
  rw [w009671 hk]; positivity

theorem w216459 {j : ℕ} (hj : j < s) :
    240 * w004386 k s ≤ w749975 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (w948224 hk).2
      (w124505 (s := s) hk 0).le
    rw [w009671 hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), w439502 hk hj, w124505 (s := s) hk j]

omit hk in
theorem w410094 {j : ℕ} (hj : j < s) :
    w273444 k s j = w273444 k s (j + 1) + w871036 k * w749975 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [w273444, w273444, e, Finset.sum_insert (by simp)]
  ring

theorem w075278 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : w273444 k s j ≤ w273444 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := w410094 (k := k) (show j < s by omega)
    have := mul_pos (w318020 hk) (w124505 (s := s) hk j)
    linarith [ih (by omega)]

theorem w138054 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : w273444 k s j ≤ 2 / 3 := by
  refine (w075278 hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, w749975 k s i =
      ∑ i ∈ Finset.range s, w749975 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (w749975 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (w180944 (s := s) hk le_rfl) (w318020 hk).le
  have h5 : 1 ≤ w871036 k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold w871036; nlinarith
  have w911673 := le_mul_of_one_le_left (w124505 (s := s) hk 0).le h5
  rw [w273444, e]
  linarith [w682733 (s := s) hk s, w682733 (s := s) hk 1,
    w216459 hk hs]

theorem w318937 {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    w936705 k s j + 2 * w004386 k s ≤ w936705 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (w854359 (s := s) hk).le
  unfold w936705
  linarith

end w836271

end w403962.v823908
