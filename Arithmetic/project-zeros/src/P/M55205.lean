module
public import P.M75473
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w350457

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.w651662

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem w973802 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have w491374 : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log w491374
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log w491374).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem w147013 (hN : v037641 h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ w118222 (w841399 h)) : ¬ w185362 h η β k := by
  rintro ⟨h1, -⟩
  simp only [w118222, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.w496059
  unfold w841399 at h1 hμ
  norm_num at hμ
  nlinarith

theorem w846007 (hN : v037641 h η β r k₀) {l : ℕ} (hl : l ≤ w021946 β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    w614566 h β r b₁ (r * b₁) l μ ≤ w614566 h β r b₂ (r * b₂) l μ := by
  have ha : 0 < w841399 h := by unfold w841399; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < w288658 β r := by
    have := hN.w879364; unfold w288658; positivity
  unfold w614566
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : w841399 h * b₁ ≤ w841399 h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (w841399 h * b₁) μ ≤ min (w841399 h * b₂) μ := min_le_min_right _ hab
  have w304552 : min (w841399 h * b₂) μ ≤ min (w841399 h * b₁) μ + (w841399 h * b₂ - w841399 h * b₁) := by
    rcases le_total (w841399 h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (w841399 h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (w841399 h * b₂) μ]
  have hg : |max 0 (6 * min (w841399 h * b₂) μ - 3 * w841399 h * b₂ - 2 * μ) -
      max 0 (6 * min (w841399 h * b₁) μ - 3 * w841399 h * b₁ - 2 * μ)| ≤
        3 * (w841399 h * b₂ - w841399 h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have hs : |(w021946 β r : ℝ) / 2 - l| ≤ w021946 β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (w841399 h * b₂ - w841399 h * b₁) * ((w021946 β r : ℝ) / 2)) ≤
      (max 0 (6 * min (w841399 h * b₂) μ - 3 * w841399 h * b₂ - 2 * μ) -
        max 0 (6 * min (w841399 h * b₁) μ - 3 * w841399 h * b₁ - 2 * μ)) *
        ((w021946 β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * w841399 h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem w805074 (hN : v037641 h η β r k₀) {l : ℕ} (hl : l ≤ w021946 β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (w055743 : 0 ≤ b) (hb1 : b ≤ 1) : w614566 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < w841399 h := by unfold w841399; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hρ : ((w288658 β r : ℕ) : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hw : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w401770 : (0 : ℝ) < w288658 β r := by rw [hρ]; positivity
  unfold w614566
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) ≤ 3 * w841399 h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (w841399 h * b) μ]
  have hl' : (l : ℝ) ≤ w021946 β r := by exact_mod_cast hl
  have hs : (w021946 β r : ℝ) / 2 - l ≤ w021946 β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) * ((w021946 β r : ℝ) / 2 - l) ≤
      3 * w841399 h * b * ((w021946 β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) * ((w021946 β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : w841399 h * b * ((r : ℝ) + w021946 β r) ≤ w841399 h * ((r : ℝ) + w021946 β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem w751303 (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem w580195 (i j : ℕ) (k : ℤ) :
    v599355.w929785 r η k₀ i (j + 1) k ≤ v599355.w929785 r η k₀ i j k := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem w365278 {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    v599355.w929785 r η k₀ i j k = 0 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem w344726 (hN : v037641 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) (j : ℕ)
    (k : ℤ) : w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l (j + 1) k ≤
      w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k := by
  unfold w728383
  split_ifs
  · unfold w982898
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact w846007 hN hl (NNReal.coe_le_coe.mpr (w580195 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem w959776 (hN : v037641 h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ w021946 β r) (j : ℕ)
    (k : ℤ) :
    w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r)) := by
  unfold w728383
  split_ifs
  · unfold w982898
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact w805074 hN hl (by unfold w716089; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast w751303 i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem w765431 (hN : v037641 h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l j k = 0 := by
  unfold w728383
  split_ifs
  · unfold w982898
    simp only [w365278 hN.w879364 hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < w716089 h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold w614566
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * w716089 h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem w197512 (P : w189047) (j : ℕ) : Measurable (P.w321324 h η j) := by
  unfold w189047.w321324
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem w116225 {P : w189047} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.w321324 h η j μ ≤ B := by
  unfold w189047.w321324
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem w871069 {P : w189047} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.w321324 h η (j + 1) μ ≤ P.w321324 h η j μ := by
  unfold w189047.w321324
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem w171014 {P : w189047} {j : ℕ} (hP : ∀ k, P j k = 0) : P.w321324 h η j = 0 := by
  funext μ
  unfold w189047.w321324
  split_ifs
  · exact hP _
  · rfl

theorem w007155 (hN : v037641 h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    w047857.w192414 (r := w021946 β r) n fun l j μ => (Real.toNNReal (3 * w841399 h * w288658 β r) * (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η j μ +
        (if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.mp l.is_lt
  have w054873 : MeasurableSet (w851890 h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * w841399 h * w288658 β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r))) +
      Real.toNNReal (30 * w841399 h * w288658 β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (w197512 _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator w054873
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (w116225 (fun j k => w959776 hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (w871069 (fun j k => w344726 hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [w171014 (fun k => w765431 hN i l hm' k), Nat.not_lt.mpr hm']

theorem w912702 (hN : v037641 h η β r k₀) (i : ℕ) (l : Fin (w021946 β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ w118222 (w841399 h)) : (Real.toNNReal (3 * w841399 h * w288658 β r) * (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η j μ +
        (if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0)) = (Real.toNNReal (3 * w841399 h * w288658 β r) * (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) (0 : Fin (w021946 β r + 1))).w321324 h η j μ +
        (if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0)) := by
  have hst : (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) l).w321324 h η j μ =
      (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) ((0 : Fin (w021946 β r + 1)) : ℕ)).w321324 h η j μ := by
    unfold w189047.w321324
    split_ifs with h0
    · have hni := w147013 hN (w973802 hN.h_pos hN.w890138 h0).1 hμ
      unfold w728383
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem w358968 (hN : v037641 h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ w118222 (w841399 h)) (hj : j < r)
    (hc : (w593578 h η β r k₀ (v599355.w929785 r η k₀ i)).w321324 h η 0 μ ≠ 0) :
    3 * w841399 h * ((2 * r : ℝ) + w021946 β r / 2) + μ * w021946 β r / 2 ≤
      (((Real.toNNReal (3 * w841399 h * w288658 β r) * (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) (0 : Fin (w021946 β r + 1))).w321324 h η j μ +
        (if j < r then (w851890 h η k₀).indicator (fun _ => Real.toNNReal (30 * w841399 h * w288658 β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.w496059
  have w814361 := hN.w751549
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold w189047.w321324
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := w973802 hh hN.w890138 hμ0
  have hni := w147013 hN hlo hμ
  have hw : w492065 η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold w189047.w321324
    simp only [hμ0, ↓reduceIte]
    unfold w593578
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ w851890 h η k₀ := by
    obtain ⟨w578897, w053627⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast w578897) hN.w890138.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.w890138.le)) hh.le
      have := Int.add_one_le_iff.mpr w053627
      exact_mod_cast this
  have hst :
      (w728383 h η β r k₀ (v599355.w929785 r η k₀ i) ((0 : Fin (w021946 β r + 1)) : ℕ)).w321324 h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r)) := by
    unfold w189047.w321324
    simp only [hμ0, ↓reduceIte]
    unfold w728383
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < w841399 h := by unfold w841399; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hw0 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w401770 : (0 : ℝ) < w288658 β r := by unfold w288658; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) w401770).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) w401770) hN.w890138).le]
  have e1 : 3 * w841399 h * (w288658 β r : ℝ) * ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r)) =
      w841399 h * (2 - 4 / 5 * β) * w021946 β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ w814361]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * w841399 h := by
    simp only [w118222, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * w021946 β r ≤ 19 / 25 * w841399 h * w021946 β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : w841399 h * w021946 β r * β ≤ w841399 h * w021946 β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have w478572 : w841399 h * (1200 * r) ≤ w841399 h * w021946 β r := mul_le_mul_of_nonneg_left hr' ha.le
  have w836303 : 0 ≤ 30 * w841399 h * w288658 β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) w401770) hN.w890138).le
  have w678560 : 0 ≤ w841399 h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end w920300.v468098.w350457
