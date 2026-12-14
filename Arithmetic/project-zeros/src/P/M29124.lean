module
public import P.M75473
public import P.M51188

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w426205

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

variable {Φ : Type}

def w183633 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : w386538 Φ β r) : w189047 := fun j k =>
  (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * w858668 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k +
      w593578 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k) / (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem w586313 {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, v599355.w929785 r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => v599355.w929785 r η k₀ i j k) ∧
      ∀ j k, r ≤ j → v599355.w929785 r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' w610183 => ?_, fun j k hj => ?_⟩
  · unfold v599355.w929785 v599355.v407895
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold v599355.w929785 v599355.v407895
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have w693883 : ¬ j < r := by omega
    unfold v599355.w929785 v599355.v407895
    split_ifs <;> simp_all

theorem w594910 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) {k : ℤ}
    (hk : w185362 h η β k) : w492065 η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.w890138
  have hβ := hN.w496059
  have w814361 := hN.w751549
  unfold w841399 at h1 h2
  unfold w716089 at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have w306636 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have w532320 : (0 : ℤ) < k := by exact_mod_cast w306636
  refine ⟨le_trans hN.w721048 w532320.le, ?_⟩
  have w441559 : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact w441559
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem w594188 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) (x : w386538 Φ β r) :
    (w183633 h η β r k₀ x).v364617 r k₀ (w517947 η) := by
  obtain ⟨hle, hanti, w579418⟩ := w586313 (η := η) (k₀ := k₀) hN.w879364 (x.1.2 : ℕ)
  have hr := hN.w879364
  have w107972 : ∀ j k, w183633 h η β r k₀ x j k =
      (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * w858668 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k +
        w593578 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k) / (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have w570910 : ∀ k, Antitone fun j => w858668 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k := by
    intro k j j' w610183
    dsimp only
    unfold w858668
    split_ifs <;> first | exact hanti k w610183 | exact le_refl _ | exact zero_le | omega
  have w911235 : ∀ k, Antitone fun j => w593578 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k := by
    intro k j j' w610183
    dsimp only
    unfold w593578
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k w610183) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have w423948 : ∀ j k, w858668 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold w858668
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, w593578 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold w593578
    split_ifs
    · calc (r : ℝ≥0) * v599355.w929785 r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have w055743 : ∀ j k, r ≤ j → w858668 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have w693883 : ¬ j < r := by omega
    unfold w858668
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → w593578 h η β r k₀ (v599355.w929785 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have w693883 : ¬ j < r := by omega
    unfold w593578
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < w517947 η) → ¬ w185362 h η β k ∧ ¬ w492065 η k₀ k :=
    fun k hk => ⟨fun hI => hk (w594910 hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · intro j j' w610183
    dsimp only
    rw [w107972, w107972]
    gcongr
    · exact w570910 k w610183
    · exact w911235 k w610183
  · rw [w107972]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (w423948 j k)
  · rw [w107972, w055743 j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply w713276
    rw [w107972]
    unfold w858668 w593578
    simp [hI, hW]

theorem w671271 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : v037641 h η β r k₀) (x : w386538 Φ β r) :
    ((((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • w183633 h η β r k₀ x) =
      (w288658 β r : ℝ≥0) • w772776 (β := β) h η k₀ x := by
  have hr := hN.w879364
  have w492960 : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) w492960).ne'
  have hρ : (w288658 β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold w288658; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, w183633, w772776, w137839]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end w920300.v468098.w426205
