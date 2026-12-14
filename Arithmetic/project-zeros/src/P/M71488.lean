module
public import P.M31606

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w784141

open w883580 w920300.w771498 w920300.v468098

theorem w166510 (h η : ℝ) (k : ℤ) : w716089 h η k = h * w716089 1 η k := by
  simp [w716089]

theorem w583877 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    w614566 h β r b c l (h * t) = w614566 1 β r b c l t := by
  unfold w614566 w841399
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((w288658 β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem w167371 {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : w185362 h η β k ↔ w185362 1 η β k := by
  unfold w185362 w841399 w716089
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem w282091 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : w719490 h η β r l = w719490 1 η β r l := by
  funext ν k
  unfold w719490
  rw [w166510 h η k, w583877 hh]
  by_cases hk : w185362 1 η β k
  · simp only [(w167371 hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬w185362 h η β k := fun h' => hk ((w167371 hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem w846007 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    w614566 h β r b₁ (r * b₁) l μ ≤ w614566 h β r b₂ (r * b₂) l μ := by
  unfold w614566
  have ha : 0 < w841399 h := by unfold w841399; positivity
  set a := w841399 h
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(w021946 β r : ℝ) / 2 - l| ≤ (w021946 β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have w066881 : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((w021946 β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem w983996 {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ w536569 β r := by
  unfold w536569
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem w805074 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : w614566 h β r b (r * b) l μ ≤ 1 := by
  unfold w614566
  have ha : 0 < w841399 h := by unfold w841399; positivity
  set a := w841399 h
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have w736210 : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((w021946 β r : ℝ) / 2 - l) ≤
      a * ((w021946 β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) w736210).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (w021946 β r : ℝ) * b ≤ a * w021946 β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((w288658 β r : ℕ) : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le w221876, mul_nonneg ha.le hr0]

theorem w939170 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ w021946 β r)
    (ν : ℕ) (k : ℤ) : w719490 h η β r l ν k ≤ 1 := by
  unfold w719490
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := w805074 hh β r hl hb1 (w716089 h η k)
    linarith [w983996 hβ r]
  · exact zero_le_one

theorem w357729 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) (k : ℤ) :
    Antitone fun ν => w719490 h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [w719490]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply w846007 hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem w435895 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : w719490 h η β r l ν k = 0 := by
  unfold w719490
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := w983996 hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : w288658 β 0 = 0 := by simp [w288658, w021946]
      simp [w614566, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < w716089 h η k := by unfold w716089; exact mul_pos hh (Real.exp_pos _)
      have hz : w614566 h β r 0 (r * 0) l (w716089 h η k) = 0 := by
        unfold w614566
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem w736612 {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : w719490 h η β r l ν k ≠ 0) : w185362 h η β k := by
  by_contra hk
  exact hP (by simp only [w719490, hk, ↓reduceIte])

theorem w666582 {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : w185362 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [w841399, w716089] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem w084705 {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem w404293 {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < w517947 η := by
  unfold w517947
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end w920300.v468098.w784141
