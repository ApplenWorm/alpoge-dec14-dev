module
public import P.M75473

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w932334

open w920300.v468098

open Classical

theorem w549737 {h β : ℝ} {r : ℕ} (hh : 0 < h) (b c : ℝ) (l : ℕ) (E : ℝ) :
    w614566 h β r b c l (h * E) = w614566 1 β r b c l E := by
  unfold w614566 w841399
  rw [show 7 / 5 * h * b = h * (7 / 5 * 1 * b) by ring, ← mul_min_of_nonneg _ _ hh.le,
    show 6 * (h * min (7 / 5 * 1 * b) E) - 3 * (7 / 5 * h) * b - 2 * (h * E) =
      h * (6 * min (7 / 5 * 1 * b) E - 3 * (7 / 5 * 1) * b - 2 * E) by ring,
    show ∀ X : ℝ, max 0 (h * X) = h * max 0 X from fun X => by
      rw [mul_max_of_nonneg _ _ hh.le, mul_zero]]
  rw [show ∀ X Y Z : ℝ, 3 * (7 / 5 * h) * X + h * Y * Z = h * (3 * (7 / 5 * 1) * X + Y * Z) from
      fun X Y Z => by ring,
    show 3 * (7 / 5 * h) * (w288658 β r : ℝ) = h * (3 * (7 / 5 * 1) * w288658 β r) by ring,
    mul_div_mul_left _ _ hh.ne']

theorem w356584 {h η β : ℝ} (hh : 0 < h) (k : ℤ) : w185362 h η β k ↔ w185362 1 η β k := by
  simp only [w185362, w841399, w716089, mul_one, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> nlinarith

theorem w849958 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ}
    (hk : w185362 h η β k) :
    0 < k ∧ 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 ∧ k < w517947 η := by
  rw [w356584 hh] at hk
  simp only [w185362, w841399, w716089, one_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : (1.33 : ℝ) ≤ Real.exp (k * η) := by norm_num at h1 ⊢; linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 1.47 := by norm_num at h2 ⊢; linarith
  have w532320 : 0 < (k : ℝ) * η := by
    rw [← Real.one_lt_exp_iff]
    norm_num at e1; linarith
  have w306636 : (0 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨by exact_mod_cast w306636, e1, e2, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num at e2; linarith
  unfold w517947
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem w846007 {h β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ w021946 β r) (μ : ℝ) {b b' : ℝ}
    (hb : b ≤ b') : w614566 h β r b (r * b) l μ ≤ w614566 h β r b' (r * b') l μ := by
  have ha : 0 < w841399 h := by unfold w841399; positivity
  unfold w614566
  apply div_le_div_of_nonneg_right _ (by positivity)
  set a := w841399 h
  have hab : a * b ≤ a * b' := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right _ hab
  have w304552 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h1, min_eq_right (h1.trans hab)]
      nlinarith
  have hg : |max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) - max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)|
      ≤ 3 * (a * (b' - b)) := by
    have habs := abs_max_sub_max_le_abs (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
      (6 * min (a * b) μ - 3 * a * b - 2 * μ) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at habs
    refine habs.trans ?_
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (sub_nonneg.2 hb)
  set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  set M' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
  rcases le_total 0 ((w021946 β r : ℝ) / 2 - l) with hs | hs
  · have := mul_nonneg (by linarith : 0 ≤ M' - M + 3 * (a * (b' - b))) hs
    have := mul_nonneg hd (by positivity : (0 : ℝ) ≤ r + l)
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (M' - M)) (neg_nonneg.2 hs)
    have := mul_nonneg hd (by linarith : (0 : ℝ) ≤ r + w021946 β r - l + r)
    nlinarith

theorem w357729 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ w021946 β r) (k : ℤ) :
    Antitone fun ν => w719490 h η β r l ν k := by
  intro ν ν' hνν'
  simp only [w719490]
  split_ifs with hI
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply w846007 hh hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hνν') (Nat.cast_nonneg _)
  · exact le_rfl

theorem w983996 {β : ℝ} (w960517 : β ≤ 4) (r : ℕ) : 0 ≤ w536569 β r := by
  unfold w536569
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem w435895 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (w960517 : β ≤ 4) (l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : w719490 h η β r l ν k = 0 := by
  simp only [w719490]
  split_ifs with hI
  · rw [Real.toNNReal_eq_zero]
    have hθ := w983996 w960517 r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : w288658 β 0 = 0 := by simp [w288658, w021946]
      simpa [w614566, h0] using hθ
    · have hμ : 0 < w716089 h η k := by unfold w716089; positivity
      have hb : max 0 (1 - (ν : ℝ) /     r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (by   exact_mod_cast hr)]
        exact_mod_cast hν
      rw [hb]
      have hz : w614566 h β r 0 (r * 0) l (w716089 h η k) = 0 := by
        unfold w614566
        simp only [mul_zero, zero_div,   add_zero, min_eq_left hμ.le, zero_sub]
        rw [max_eq_left (by linarith)]
        simp
      linarith
  · rfl

theorem w939170 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (w877520 : β ≤ 3) (hr : 1 ≤ r)
    (l ν : ℕ) (k : ℤ) : w719490 h η β r l ν k ≤ 1 := by
  simp only [w719490]
  split_ifs with hI
  · rw [Real.toNNReal_le_one]
    have ha : 0 < w841399 h := by unfold w841399; positivity
    have hμ : 0 < w716089 h η k := by unfold w716089; positivity
    have w373281 : w716089 h η k ≤ w841399 h * (1 + β) := hI.2
    have hρ : (0 : ℝ) < w288658 β r := by
      unfold w288658; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast; positivity
    set a := w841399 h
    set μ := w716089 h η k
    set b := max 0 (1 - (ν : ℝ) / r)
    have w055743 : 0 ≤ b := le_max_left _ _
    have hb1 : b ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ (ν : ℝ) / r := by positivity
      linarith)
    have hA : 0 < 3 * a * w288658 β r := by positivity
    have w211035 : w536569 β r * (3 * a * w288658 β r) = (2 - β / 2) * w021946 β r * a := by
      unfold w536569; field_simp
    set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
    have w646646 : 0 ≤ M := le_max_left _ _
    have w045458 : M ≤ μ := by
      apply max_le hμ.le
      rcases le_total (a * b) μ with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr' : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
    have w227885 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : M * ((w021946 β r : ℝ) / 2 - l) ≤ M * ((w021946 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) w646646
    have h2 : M * ((w021946 β r : ℝ) / 2) ≤ μ * ((w021946 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right w045458 (by positivity)
    have h3 : μ * ((w021946 β r : ℝ) / 2) ≤ a * (1 + β) * ((w021946 β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right w373281 (by positivity)
    have h4 : 3 * a * (r * b + w021946 β r * b / 2) ≤ 3 * a * (r + w021946 β r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h5 : 0 ≤ (3 - β) * (a * w021946 β r) := mul_nonneg (by linarith) (by positivity)
    have w911673 : 0 ≤ a * r := by positivity
    unfold w614566
    rw [sub_le_iff_le_add, div_le_iff₀ hA, add_mul, w211035]
    unfold w288658
    push_cast
    nlinarith
  · exact zero_le_one

theorem w409362 {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (w713276 : w719490 h η β r l ν k ≠ 0) : w185362 h η β k := by
  by_contra hI
  exact w713276 (by simp [w719490, hI])

theorem w558207 {r : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (w127870 : ∀ ν ν', ν' ≤ ν → p ν → p ν') (hlt : ∀ ν, p ν → ν < r) (ν : ℕ) :
    p ν ↔ ν < ((Finset.range r).filter p).card := by
  constructor
  · intro hc
    have hsub : Finset.range (ν + 1) ⊆ (Finset.range r).filter p := by
      intro ν' hν'
      rw [Finset.mem_range] at hν'
      have := w127870 ν ν' (Nat.lt_succ_iff.1 hν') hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ this), this⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hν
    by_contra hc
    have hsub : (Finset.range r).filter p ⊆ Finset.range ν := by
      intro ν' hν'
      rw [Finset.mem_range]
      by_contra w112245
      exact hc (w127870 ν' ν (not_lt.1 w112245) (Finset.mem_filter.1 hν').2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega


end w920300.w932334
