module
public import P.M85265

@[expose] public section

noncomputable section
namespace w883580.w579144

open scoped BigOperators

variable {e al w353116 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem w665137 (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem w819886 (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem w487783 (h : v724991 e al w353116 ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.w126749
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.w917391]
  exact_mod_cast this

theorem v105993 : T e al w353116 ω 0 = min (w853626 al w353116) (ω 0 + 1 - w456816 e) := rfl

theorem w031653 (i : ℕ) : T e al w353116 ω (i + 1) =
    max 0 (min (min (T e al w353116 ω i) (ω (i + 1) + 1 - w456816 e)) (T e al w353116 ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem w853156 : w853626 al w353116 ≤ 1 / 2 := min_le_left _ _

theorem w844051 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : 0 ≤ T e al w353116 ω i := by
  cases i with
  | zero =>
    rw [v105993]
    refine le_min ?_ ?_
    · unfold w853626; exact le_min (by norm_num) (by linarith [h.w658188, h.w851020])
    · unfold w456816; linarith [h.w882158 0, h.w174030]
  | succ i => rw [w031653]; exact le_max_left _ _

theorem w247644 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : T e al w353116 ω (i + 1) ≤ T e al w353116 ω i := by
  rw [w031653]; exact max_le (w844051 h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem w668450 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : T e al w353116 ω i ≤ w853626 al w353116 := by
  induction i with
  | zero => rw [v105993]; exact min_le_left _ _
  | succ i ih => exact (w247644 h i).trans ih

theorem w471427 (h : v724991 e al w353116 ω n i₀) (k : ℕ) :
    T e al w353116 ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (w668450 h _).trans (w853156.trans (le_max_right _ _))
  | succ k ih =>
    have w922698 : ω (i₀ + k + 1) = 0 := h.w052129 _ (by omega)
    have w333658 : ω (i₀ + k) = 0 := h.w052129 _ (by omega)
    have h1 : T e al w353116 ω (i₀ + k + 1) ≤ max 0 (T e al w353116 ω (i₀ + k) - 2 * e) := by
      rw [w031653, w922698, w333658]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al w353116 ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.w126749, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem w464596 (h : v724991 e al w353116 ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al w353116 ω i = 0 := by
  have he := h.w126749
  have hn3 := w487783 h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.w917391]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := w471427 h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (w844051 h _)

theorem w263417 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : 0 ≤ w927159 e al w353116 ω i := by
  unfold w927159
  split_ifs
  · exact w844051 h i
  · exact le_min (w844051 h i) h.w851020.le

theorem w115929 (i : ℕ) : w927159 e al w353116 ω i ≤ T e al w353116 ω i := by
  unfold w927159
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem w803169 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    q e al w353116 ω n i = w927159 e al w353116 ω i + T e al w353116 ω (i + 1) + q e al w353116 ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al w353116 ω (i + 1) = 0 := w464596 h _ (by omega)
    have w578897 : w927159 e al w353116 ω (i + 1) ≤ T e al w353116 ω (i + 1) := w115929 _
    have hk : w927159 e al w353116 ω (i + 1) = 0 := le_antisymm (by linarith) (w263417 h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem w434484 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ w825613.w742702 (w868153 al w353116) ω i ∧ ω i ≤ w825613.w742702 (w868153 al w353116) ω i ∧
      w825613.w742702 (w868153 al w353116) ω i - ω i ≤ max (w868153 al w353116) 0 := by
  unfold w825613.w742702
  split_ifs with hi
  · subst hi
    have w254759 := h.w010805 (Nat.zero_le (0 + 1))
    have hm := le_max_right (w868153 al w353116) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.w010805 (by omega), h.w010805 (by omega), ?_⟩
    have hs := h.w538826 (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem w593079 (i : ℕ) : w034423 e al w353116 ω (i + 1) = w397505 e ω i := by
  simp [w034423, w397505, w825613.w321511, w825613.w136937, w825613.w742702]

theorem w998752 (h : v724991 e al w353116 ω n i₀) (hg : w868153 al w353116 < 0) (i : ℕ) : ω i = 0 := by
  have w424931 : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.w538826 j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (w424931 (i + k))
  have h1 := hk i₀
  rw [h.w052129 (i + i₀) (by omega)] at h1
  linarith [h.w882158 i]

theorem w636524 (h : v724991 e al w353116 ω n i₀) :
    Antitone (T e al w353116 ω) ∧ ∀ i, n - 1 ≤ i → T e al w353116 ω i = 0 :=
  ⟨antitone_nat_of_succ_le (w247644 h), fun i hi => w464596 h i hi⟩

theorem w266981 (h : v724991 e al w353116 ω n i₀) (i : ℕ) : v918804 e al w353116 ω i ≤ 1 - al := by
  have hT := w668450 h i
  have hs : w853626 al w353116 ≤ 1 - al + w353116 := min_le_right _ _
  have w789970 := h.w658188
  unfold v918804 w927159
  split_ifs with hc
  · linarith
  · rcases le_total (T e al w353116 ω i) w353116 with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem w213000 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    w397505 e ω i ≤ w034423 e al w353116 ω i ∧ w034423 e al w353116 ω (i + 1) ≤ w397505 e ω i := by
  refine ⟨?_, (w593079 i).le⟩
  have h1 := (w434484 h i).1
  unfold w034423 w397505 w825613.w321511 w825613.w136937
  exact max_le_max (by linarith) le_rfl

theorem w024791 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    w034423 e al w353116 ω i - w397505 e ω i ≤ max (w868153 al w353116) 0 ∧ max (w868153 al w353116) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold w868153; linarith [h.w658188, h.w851020]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := w434484 h i
  have hs := h.w538826 i
  have hm := le_max_right (w868153 al w353116) 0
  unfold w034423 w397505 w825613.w321511 w825613.w136937
  refine (w819886 _ _).trans (max_le ?_ hm)
  linarith

theorem w371635 (h : v724991 e al w353116 ω n i₀) (i : ℕ) :
    0 ≤ q e al w353116 ω n i ∧ q e al w353116 ω n i ≤ p e al w353116 ω n i ∧ p e al w353116 ω n i ≤ n ∧
      p e al w353116 ω n (i + 1) ≤ q e al w353116 ω n i := by
  have w528198 : ∀ l, 0 ≤ w927159 e al w353116 ω l := w263417 h
  have w602379 : ∀ l, w927159 e al w353116 ω l ≤ T e al w353116 ω l := fun l => w115929 l
  have w240723 : ∀ l, 0 ≤ v918804 e al w353116 ω l := fun l => by unfold v918804; linarith [w602379 l]
  have htT : ∀ l, v918804 e al w353116 ω l ≤ T e al w353116 ω l := fun l => by unfold v918804; linarith [w528198 l]
  have hq : ∀ l, 0 ≤ q e al w353116 ω n l := fun l =>
    add_nonneg (w528198 l) (Finset.sum_nonneg fun m _ => add_nonneg (w844051 h m) (w528198 m))
  have w117673 : ∀ l, T e al w353116 ω l ≤ 1 / 2 := fun l => (w668450 h l).trans w853156
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [w240723 i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al w353116 ω l + w927159 e al w353116 ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al w353116 ω l + w927159 e al w353116 ω l) 1
        (fun l _ => by linarith [w117673 l, w602379 l])
      simpa using this
    have hn3 := w487783 h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al w353116 ω n i = T e al w353116 ω i + ∑ l ∈ Finset.Ioo i n, (T e al w353116 ω l + w927159 e al w353116 ω l) := by
      unfold p q v918804; ring
    rw [hp]; linarith [w117673 i]
  · show q e al w353116 ω n (i + 1) + v918804 e al w353116 ω (i + 1) ≤ q e al w353116 ω n i
    rw [w803169 h i]; linarith [htT (i + 1), w528198 i]

theorem w827391 (h : v724991 e al w353116 ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * w456816 e) * w397505 e ω i +
        (ω i + al - w353116 - w456816 e) * (w034423 e al w353116 ω i - w397505 e ω i)) =
      ∑ i ∈ Finset.range n, (w034423 e al w353116 ω i ^ 2 + w397505 e ω i ^ 2) := by
  have w220495 : ∀ i, ((2 * ω i + 1 - 2 * w456816 e) * w397505 e ω i +
      (ω i + al - w353116 - w456816 e) * (w034423 e al w353116 ω i - w397505 e ω i)) - (w034423 e al w353116 ω i ^ 2 + w397505 e ω i ^ 2) =
      w034423 e al w353116 ω (i + 1) * ((w825613.w742702 (w868153 al w353116) ω (i + 1) - ω (i + 1)) / 2 - w868153 al w353116 / 2) -
      w034423 e al w353116 ω i * ((w825613.w742702 (w868153 al w353116) ω i - ω i) / 2 - w868153 al w353116 / 2) := by
    intro i
    have hp : w825613.w742702 (w868153 al w353116) ω (i + 1) = ω i := by simp [w825613.w742702]
    have hx2 : w034423 e al w353116 ω i ^ 2 = w034423 e al w353116 ω i * ((w825613.w742702 (w868153 al w353116) ω i + ω i) / 2 - e) := w665137 _
    have hy2 : w397505 e ω i ^ 2 = w397505 e ω i * ((ω i + ω (i + 1)) / 2 - e) := w665137 _
    rw [hp, hx2, hy2, w593079]
    unfold w456816 w868153; ring
  have hF0 : w034423 e al w353116 ω 0 * ((w825613.w742702 (w868153 al w353116) ω 0 - ω 0) / 2 - w868153 al w353116 / 2) = 0 := by
    rcases le_or_gt 0 (w868153 al w353116) with hg | hg
    · have hp0 : w825613.w742702 (w868153 al w353116) ω 0 = ω 0 + w868153 al w353116 := by simp [w825613.w742702, max_eq_left hg]
      rw [hp0]; ring
    · have hb : w034423 e al w353116 ω 0 = 0 := by
        have hz := w998752 h hg
        unfold w034423 w825613.w321511 w825613.w742702
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.w126749])
      rw [hb, zero_mul]
  have hFn : w034423 e al w353116 ω n * ((w825613.w742702 (w868153 al w353116) ω n - ω n) / 2 - w868153 al w353116 / 2) = 0 := by
    have hn := w487783 h
    have hb : w034423 e al w353116 ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [w593079]
      unfold w397505 w825613.w136937
      rw [h.w052129 m (by omega), h.w052129 (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.w126749])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * w456816 e) * w397505 e ω i +
      (ω i + al - w353116 - w456816 e) * (w034423 e al w353116 ω i - w397505 e ω i)) - (w034423 e al w353116 ω i ^ 2 + w397505 e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => w220495 i),
      Finset.sum_range_sub (fun i => w034423 e al w353116 ω i * ((w825613.w742702 (w868153 al w353116) ω i - ω i) / 2 - w868153 al w353116 / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end w883580.w579144
