module

public import P.M09839
public import P.M94009

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w137839.w488191

open w883580 w357961 w920300.v468098

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem w536256 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ w851890 h η k₀ ↔ w492065 η k₀ k := by
  have w354342 : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold w851890 w492065
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [w354342 hk']
    · by_contra hk
      have hk' : (w517947 η : ℝ) ≤ k := by exact_mod_cast (by omega : w517947 η ≤ k)
      linarith [w354342 hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [w354342 this]
    · have : (k : ℝ) + 1 ≤ w517947 η := by exact_mod_cast (by omega : k + 1 ≤ w517947 η)
      linarith [w354342 this]

theorem w987051 (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem w056370 (hN : v037641 h η β r k₀) {b : ℝ} (w055743 : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    w614566 h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < w841399 h := by unfold w841399; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hden : 0 < 3 * w841399 h * (w288658 β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ w841399 h * b := mul_nonneg ha.le w055743
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold w614566
  set M := max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) with hM
  have w646646 : 0 ≤ M := le_max_left _ _
  have w123384 : M ≤ w841399 h * b :=
    max_le hab (by linarith [min_le_left (w841399 h * b) μ, min_le_right (w841399 h * b) μ])
  have h1 : M * ((w021946 β r : ℝ) / 2 - l) ≤ w841399 h * b * ((w021946 β r : ℝ) / 2) :=
    calc M * ((w021946 β r : ℝ) / 2 - l) ≤ M * ((w021946 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) w646646
      _ ≤ w841399 h * b * ((w021946 β r : ℝ) / 2) := mul_le_mul_of_nonneg_right w123384 (by positivity)
  have h2 : w841399 h * b * (3 * r + 2 * w021946 β r) ≤ w841399 h * (3 * r + 2 * w021946 β r) := by
    have hb' : w841399 h * b ≤ w841399 h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ w841399 h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem w848307 (hN : v037641 h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have w018422 : 10 * η ≤ 1 / 200 := by linarith [hN.w551512, hN.w496059]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hb1 : (v599355.w929785 r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast w987051 i j k
  unfold w728383
  split_ifs with hI hW hj
  · unfold w982898
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [w056370 hN (NNReal.coe_nonneg (v599355.w929785 r η k₀ i j k)) hb1 l (w716089 h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (w288658 β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.w751549.le w424520]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem w327316 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) (i : ℕ) (l : Fin (w021946 β r + 1)) (j : ℕ)
    (μ : ℝ) : w835683 h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * w714283 h β r * w155692 h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.w890138
  have ha : 0 < w841399 h := by unfold w841399; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w083854 : (0 : ℝ) < w288658 β r := by rw [hρ]; positivity
  have w832663 : 0 < w841399 h * w288658 β r := mul_pos ha w083854
  have w543890 : 0 < 3 * w841399 h * (w288658 β r : ℝ) := by nlinarith
  have w137374 : 0 < 30 * w841399 h * (w288658 β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.mp l.isLt
  have w112801 := w425524 hN i hl
  unfold w835683 w155692 w189047.w321324
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have w578897 : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have w053627 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have w491374 : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right w578897 hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log w491374, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right w053627 hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log w491374, div_le_iff₀ hh] at he
      linarith
    have w054873 : μ ∈ w851890 h η k₀ ↔ w492065 η k₀ k := w536256 hh hη h1 h2
    by_cases w462557 : j < r ∧ w492065 η k₀ k
    · rw [if_pos w462557, if_pos w462557.1, Set.indicator_apply, if_pos (w054873.2 w462557.2)]
      have hP := w848307 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP w543890.le
      have w482674 : (((3 : ℕ) : ℝ≥0) * w714283 h β r : ℝ) = 3 * w841399 h * w288658 β r := by
        unfold w714283
        rw [Real.coe_toNNReal _ w832663.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [w482674, Real.coe_toNNReal _ w543890.le, Real.coe_toNNReal _ w137374.le]
      nlinarith [hm]
    · have hP0 : w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k = 0 := by
        by_contra w713276
        obtain ⟨hk₁, hk₂⟩ := w112801.2.2.2 j k w713276
        by_cases hj : j < r
        · exact w462557 ⟨hj, hk₁, hk₂⟩
        · exact w713276 (w112801.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (w851890 h η k₀).indicator
          (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => w462557 ⟨hj, w054873.1 hm⟩)]
        · rfl
      rw [if_neg w462557, hP0, hI0]
      simp
  · have hI0 : (if j < r then (w851890 h η k₀).indicator
        (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end w920300.v468098.w137839.w488191
