module

public import P.M48202

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w784141

open w920300.v468098

theorem w111867 {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (w917417 : b ≤ b') {l : ℕ}
    (hl : l ≤ w021946 β r) (μ : ℝ) :
    w614566 h β r b (r * b) l μ ≤ w614566 h β r b' (r * b') l μ := by
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have hden : 0 ≤ 3 * w841399 h * (w288658 β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold w614566
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := w841399 h
  set r' := (w021946 β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have w304552 : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have w404670 : 0 ≤ T := le_max_left _ _
  have w388132 : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have w750152 : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) w308160]
  have w745081 : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem w895030 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ w021946 β r) (μ : ℝ) : w614566 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hden : 0 < 3 * w841399 h * (w288658 β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold w614566
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := w841399 h
  set r' := (w021946 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have w404670 : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have w553500 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem w994532 {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : w614566 h β r 0 0 l μ = 0 := by
  unfold w614566
  have hm : max 0 (6 * min (w841399 h * 0) μ - 3 * w841399 h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem w379133 {h η β : ℝ} {r : ℕ} (ω : w189047) (l j : ℕ) (k : ℤ) :
    w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (w614566 h β r (ω j k) (r * ω j k) l (w716089 h η k)).toNNReal := by
  simp [w982898]

theorem w966125 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : w189047} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [w379133, h0]
  have hμ : 0 < w716089 h η k := by unfold w716089; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [w994532 l hμ]
  simp

theorem w487992 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : w189047} {l j : ℕ} {k : ℤ}
    (hl : l ≤ w021946 β r) (h1 : ω j k ≤ 1) :
    w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [w379133, Real.toNNReal_le_one]
  exact w895030 hh hr (by exact_mod_cast h1) hl _

theorem w678624 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : w189047} {l j : ℕ} {k : ℤ}
    (hl : l ≤ w021946 β r) (hs : ω (j + 1) k ≤ ω j k) :
    w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [w379133, w379133]
  exact Real.toNNReal_le_toNNReal
    (w111867 hh (by exact_mod_cast hs) hl _)

theorem w751303 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem w580195 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    v599355.w929785 r η k₀ i (j + 1) k ≤ v599355.w929785 r η k₀ i j k := by
  unfold v599355.w929785 v599355.v407895
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem w365278 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    v599355.w929785 r η k₀ i j k = 0 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem w323458 {η : ℝ} (hη : 0 < η) : 0 < w517947 η := by
  unfold w517947
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem w117382 {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (w713276 : v599355.w929785 r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < w517947 η := by
  unfold v599355.w929785 at w713276
  split_ifs at w713276 with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (w323458 hη)⟩
  · exact absurd rfl w713276
  · exact absurd rfl w713276

theorem w904235 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {w914655 : Φ × Fin (r + 1) → w189047}
    (w246849 : ∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k))
    (hle : ∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) (x : w386538 Φ β r) :
    (w459410 (β := β) h η w914655 x).v364617 r k₀ (w517947 η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, w914655 x.1 (j + 1) k ≤ w914655 x.1 j k := by
    intro j k
    have h1 := w246849 x.1 j k
    have h2 : (0 : ℝ) ≤ w914655 x.1 j k := NNReal.coe_nonneg _
    have h3 : ((w914655 x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ w914655 x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k w713276 => ?_⟩
  · exact w678624 hh hl (hs j k)
  · exact w487992 hh hr hl ((hle _ _ _).trans (w751303 _ _ _ _ _ _))
  · apply w966125 hh
    exact le_antisymm ((hle _ _ _).trans (w365278 hr η k₀ _ hj k).le) bot_le
  · have h0 : w914655 x.1 j k ≠ 0 := fun h0 => w713276 (w966125 hh h0)
    have h1 : v599355.w929785 r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact w117382 hη hk₀ h1

theorem w923595 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : w386538 Φ β r) :
    (w053920 (β := β) h η k₀ x).v364617 r k₀ (w517947 η) := by
  have hl : (x.2 : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k w713276 => ?_⟩
  · by_cases hI : w185362 h η β k
    · simp only [w053920, w728383, hI, ↓reduceIte]
      exact w678624 hh hl (w580195 _ _ _ _ _ _)
    · simp only [w053920, w728383, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [w053920, w728383]
    split_ifs with hI hW hj
    · exact w487992 hh hr hl (w751303 _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le w424520]
    all_goals simp
  · simp only [w053920, w728383]
    split_ifs with hI hW hj'
    · exact w966125 hh (w365278 hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [w053920, w728383] at w713276
    split_ifs at w713276 with hI hW
    · obtain ⟨-, w532320, w578897⟩ := w032203 hh hη hβ' hI
      exact ⟨hk₀.trans w532320, w578897⟩
    all_goals first | exact hW | exact absurd rfl w713276

end w920300.v468098.w784141
