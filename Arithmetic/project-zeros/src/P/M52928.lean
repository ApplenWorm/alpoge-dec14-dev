module
public import P.M75473

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace w597998

theorem w047268 {A b μ : ℝ} (w914168 : 0 ≤ A * b) :
    max 0 (6 * min (A * b) μ - 3 * A * b - 2 * μ) ≤ A * b := by
  apply max_le w914168
  rcases le_total (A * b) μ with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

theorem w895984 {A b₁ b₂ μ : ℝ} (hA : 0 ≤ A) (hb : b₁ ≤ b₂) :
    |max 0 (6 * min (A * b₂) μ - 3 * A * b₂ - 2 * μ) - max 0 (6 * min (A * b₁) μ - 3 * A * b₁ - 2 * μ)|
      ≤ 3 * A * (b₂ - b₁) := by
  have w914168 : A * b₁ ≤ A * b₂ := mul_le_mul_of_nonneg_left hb hA
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem w787894 (hh : 0 < h) : 0 < w841399 h := by unfold w841399; positivity

theorem w358467 (hr : 1 ≤ r) : (0 : ℝ) < w288658 β r := by
  have : 0 < w288658 β r := by unfold w288658; omega
  exact_mod_cast this

theorem w967887 (hh : 0 < h) (k : ℤ) : 0 < w716089 h η k := mul_pos hh (Real.exp_pos _)

theorem w983996 (hN : v037641 h η β r k₀) : 0 ≤ w536569 β r := by
  have := hN.w496059
  unfold w536569
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem w846007 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ w021946 β r) (μ : ℝ) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) : w614566 h β r b₁ (r * b₁) l μ ≤ w614566 h β r b₂ (r * b₂) l μ := by
  have ha := w787894 hh
  have hD : 0 < 3 * w841399 h * (w288658 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (w358467 hr)
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hT := w895984 (μ := μ) ha.le hb
  rw [abs_le] at hT
  unfold w614566
  refine div_le_div_of_nonneg_right ?_ hD.le
  generalize max 0 (6 * min (w841399 h * b₁) μ - 3 * w841399 h * b₁ - 2 * μ) = T₁ at hT ⊢
  generalize max 0 (6 * min (w841399 h * b₂) μ - 3 * w841399 h * b₂ - 2 * μ) = T₂ at hT ⊢
  obtain ⟨w857782, w944431⟩ := hT
  have h1 : 0 ≤ (T₂ - T₁ + 3 * w841399 h * (b₂ - b₁)) * (((w021946 β r : ℝ) / 2 - l) + (w021946 β r : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (3 * w841399 h * (b₂ - b₁) - (T₂ - T₁)) * ((w021946 β r : ℝ) / 2 - ((w021946 β r : ℝ) / 2 - l)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ w841399 h * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  linarith

theorem w805074 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {b : ℝ} (w055743 : 0 ≤ b) (hb1 : b ≤ 1) :
    w614566 h β r b (r * b) l μ ≤ 1 := by
  have ha := w787894 hh
  have hD : 0 < 3 * w841399 h * (w288658 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (w358467 hr)
  have hT := w047268 (μ := μ) (mul_nonneg ha.le w055743)
  have w404670 := le_max_left (0 : ℝ) (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ)
  have w194284 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold w614566
  rw [div_le_one hD, w194284]
  generalize max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) = T at hT w404670 ⊢
  have e1 : T * ((w021946 β r : ℝ) / 2 - l) ≤ T * ((w021946 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) w404670
  have e2 : T * ((w021946 β r : ℝ) / 2) ≤ w841399 h * b * ((w021946 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have w694113 : 0 ≤ w841399 h * r * (1 - b) := mul_nonneg (mul_nonneg ha.le hr0) (by linarith)
  have w033666 : 0 ≤ w841399 h * w021946 β r * (1 - b) := mul_nonneg (mul_nonneg ha.le w221876) (by linarith)
  have w574061 : 0 ≤ w841399 h * r := mul_nonneg ha.le hr0
  have w727708 : 0 ≤ w841399 h * w021946 β r := mul_nonneg ha.le w221876
  linarith

theorem w461353 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ w021946 β r) (μ : ℝ) {b : ℝ} (w055743 : 0 ≤ b) :
    0 ≤ w614566 h β r b (r * b) l μ := by
  have ha := w787894 hh
  have hD : 0 < 3 * w841399 h * (w288658 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) (w358467 hr)
  have hT := w047268 (μ := μ) (mul_nonneg ha.le w055743)
  have w404670 := le_max_left (0 : ℝ) (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ)
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  unfold w614566
  refine div_nonneg ?_ hD.le
  generalize max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) = T at hT w404670 ⊢
  have e1 : 0 ≤ T * ((w021946 β r : ℝ) - l) := mul_nonneg w404670 (by linarith)
  have e2 : T * ((w021946 β r : ℝ) / 2) ≤ w841399 h * b * ((w021946 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have w694113 : 0 ≤ w841399 h * r * b := mul_nonneg (mul_nonneg ha.le hr0) w055743
  have w033666 : 0 ≤ w841399 h * w021946 β r * b := mul_nonneg (mul_nonneg ha.le w221876) w055743
  linarith

theorem w994532 (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : w614566 h β r 0 0 l μ = 0 := by
  have hm : max (0 : ℝ) (6 * min (w841399 h * 0) μ - 3 * w841399 h * 0 - 2 * μ) = 0 := by
    simp only [mul_zero, min_eq_left hμ.le, sub_zero, zero_sub]
    exact max_eq_left (by linarith)
  unfold w614566
  rw [hm]
  simp

theorem w379133 (ω : w189047) (l j : ℕ) (k : ℤ) :
    w982898 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      Real.toNNReal (w614566 h β r (ω j k) (r * ω j k) l (w716089 h η k)) := by
  simp only [w982898, NNReal.coe_mul, NNReal.coe_natCast]

theorem w203512 (ω : w189047) (l j : ℕ) (k : ℤ) :
    w809602 h η β r ω l j k = Real.toNNReal (w614566 h β r (ω j k) (r * ω j k) l (w716089 h η k)) :=
  w379133 ω l j k

theorem w609972 (hh : 0 < h) (hr : 1 ≤ r) {l : ℕ} (hl : l ≤ w021946 β r) (μ : ℝ) {x y : ℝ≥0} (hxy : x ≤ y) :
    Real.toNNReal (w614566 h β r x (r * x) l μ) ≤ Real.toNNReal (w614566 h β r y (r * y) l μ) :=
  Real.toNNReal_le_toNNReal (w846007 hh hr hl μ (by exact_mod_cast hxy))

theorem w933711 (hh : 0 < h) (hr : 1 ≤ r) (l : ℕ) (μ : ℝ) {x : ℝ≥0} (hx : x ≤ 1) :
    Real.toNNReal (w614566 h β r x (r * x) l μ) ≤ 1 :=
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (w805074 hh hr l μ (NNReal.coe_nonneg x) (by exact_mod_cast hx))
    _ = 1 := Real.toNNReal_one

theorem w844405 (hh : 0 < h) (l : ℕ) (k : ℤ) :
    Real.toNNReal (w614566 h β r ((0 : ℝ≥0) : ℝ) (r * ((0 : ℝ≥0) : ℝ)) l (w716089 h η k)) = 0 := by
  rw [NNReal.coe_zero, mul_zero, w994532 l (w967887 hh k), Real.toNNReal_zero]

end w597998

end w920300.v468098

