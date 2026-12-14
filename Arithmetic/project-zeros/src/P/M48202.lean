module

public import P.M75473

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w784141

open w920300.v468098

theorem w278571 (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ w021946 β r := by
  unfold w021946
  exact Nat.le_ceil _

theorem w368909 {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * w021946 β r := by
  have h1 := (div_le_iff₀ hβ).1 (w278571 β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem w516616 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : w841399 h * (1 + β) ≤ μ ∨ μ ≤ w841399 h * (1 - β / 2)) :
    3 * w841399 h * ((r : ℝ) * b + w021946 β r * b / 2) +
        max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) * ((w021946 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * w021946 β r * w841399 h := by
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have w227885 := w368909 hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := w841399 h
  set r' := (w021946 β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have w404670 : 0 ≤ T := le_max_left _ _
  have w294159 : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have w623877 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT w404670
      rw [hT', zero_mul, add_zero]
      have w456038 : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' w424520]
      have w475049 := mul_le_mul_of_nonneg_left w456038 ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem w384490 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : w841399 h * (1 + β) ≤ μ ∨ μ ≤ w841399 h * (1 - β / 2)) :
    w614566 h β r b (r * b) l μ ≤ w536569 β r := by
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have w083854 : 0 < (w288658 β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
    linarith
  have hN := w516616 (r := r) hh hβ hβ' hb1 l hμ
  unfold w614566 w536569
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * w841399 h * ((r : ℝ) * b + w021946 β r * b / 2) +
        max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) * ((w021946 β r : ℝ) / 2 - l)) * (3 * w288658 β r) ≤
      (2 - β / 2) * w021946 β r * w841399 h * (3 * w288658 β r) := by nlinarith
  linarith

theorem w032203 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : w185362 h η β k) :
    v599355.w314079 η β k ∧ 0 ≤ k ∧ k < w517947 η := by
  obtain ⟨h1, h2⟩ := hI
  unfold w841399 at h1 h2
  unfold w716089 at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have w694113 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (w517947 η : ℤ) := by
      unfold w517947
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem w824529 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (w333829 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ w185362 h η β k) :
    w841399 h * (1 + β) ≤ w716089 h η k ∨ w716089 h η k ≤ w841399 h * (1 - β / 2) := by
  unfold w185362 at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < w841399 h := by unfold w841399; positivity
    have w354342 : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : w716089 h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold w716089
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ w841399 h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ w841399 h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 w354342 (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem w515737 (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ w536569 β r := by
  unfold w536569
  apply div_nonneg
  · have : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem w792833 {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem w312952 {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (w333829 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {w914655 : Φ × Fin (r + 1) → w189047}
    (hle : ∀ α j k, w914655 α j k ≤ 1) (heq : ∀ α j k, v599355.w314079 η β k → w914655 α j k = v599355.v407895 r α.2 j k)
    (x : w386538 Φ β r) (j : ℕ) (k : ℤ) :
    w459410 (β := β) h η w914655 x j k - (w536569 β r).toNNReal = w934859 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [w459410, w809602, w982898, w934859, w719490]
  split_ifs with hI
  · rw [heq _ _ _ (w032203 hh hη hβ' hI).1, w792833 (w515737 β hβ' r)]
    simp [v599355.v407895]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((w914655 x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := w384490 (r := r) hh hβ hβ' hr hb x.2 (w824529 hh hη w333829 hβ' hI)
    simpa using this

theorem w278647 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : w386538 Φ β r) (j : ℕ) (k : ℤ) :
    w053920 (β := β) h η k₀ x j k - (w536569 β r).toNNReal = w934859 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [w053920, w728383, w982898, w934859, w719490]
  split_ifs with hI hW hj
  · obtain ⟨-, w532320, w578897⟩ := w032203 hh hη hβ' hI
    have hom : v599355.w929785 r η k₀ x.1.2 j k = v599355.v407895 r x.1.2 j k := by
      have w215903 : k < ⌈Real.log 2 / η⌉ := w578897
      unfold v599355.w929785
      simp [w532320, w215903]
    rw [hom, w792833 (w515737 β hβ' r)]
    simp [v599355.v407895]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold w536569
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end w920300.v468098.w784141
