module

public import P.M23841
public import P.M12059

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w805593

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466 w920300.v493898 w920300.v493898.w410893

section w230929

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem w614366 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w599257 (n := k) f h η r h β i j μ = w183593 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i).toNNReal * w826752 f h η β j μ := rfl

theorem w032846 (t : Fin N) (j : ℕ) (μ : ℝ) :
    w183593 (n := k) f h η t j μ = ∑ k' : Fin k, w189047.w321324 (w189047.w225257 fun K => f t K - k') h η j μ := by
  simp [w183593, Finset.sum_apply]

theorem w573026 (g : ℤ → ℕ) {j' j : ℕ} (w610183 : j' ≤ j) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η j μ ≤ w189047.w321324 (w189047.w225257 g) h η j' μ := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem w314416 (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> simp

theorem w818507 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (w610183 : j' ≤ j) (μ : ℝ) :
    w599257 (n := k) f h η r h β i j μ ≤ w599257 (n := k) f h η r h β i j' μ := by
  rw [w614366, w614366, w032846, w032846]
  exact add_le_add (Finset.sum_le_sum fun k' _ => w573026 _ w610183 μ)
    (mul_le_mul_of_nonneg_left (w573026 _ w610183 μ) (by positivity))

theorem w793619 (w054873 : ∀ t, w699599 β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (w713276 : w599257 (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ w889942 h η μ ∧ (w889942 h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (w889942 h η μ)
    · have hw := w054873 β.1
      have hf : f β.1 (w889942 h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply w713276
      have hz : ∀ c : ℕ, ¬ j < f β.1 (w889942 h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [w614366, w032846]
      simp only [w826752, w192810 hμ, w189047.w225257, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply w713276
    rw [w614366, w032846]
    simp [w189047.w321324, hμ, w826752]

theorem w737873 (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (w282593 : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : w889942 h η μ' = w889942 h η μ) (hK0 : 0 ≤ w889942 h η μ)
    (w112868 : (w889942 h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (w599257 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w623760 : w183593 (n := k) f h η β.1 j μ' = w183593 (n := k) f h η β.1 j μ := by
    rw [w032846, w032846]
    simp only [w192810 hμ, w192810 hμ', hK]
  have hb_eq : w826752 f h η β j μ' = w826752 f h η β j μ := by
    simp only [w826752, w192810 hμ, w192810 hμ', hK]
  have w055743 : (0 : ℝ) ≤ (w826752 f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (w826752 f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast w314416 _ j μ
  have hdiff : (w599257 (n := k) f h η r h β i j μ' : ℝ) - w599257 (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i).toNNReal : ℝ)) * (w826752 f h η β j μ : ℝ) := by
    rw [w614366, w614366, w623760, hb_eq]
    push_cast
    ring
  have hmem := w266656 hh hη hμ
  have w455385 := w266656 hh hη hμ'
  rw [hK] at w455385
  have w284902 : (0 : ℝ) ≤ (w889942 h η μ : ℝ) := by exact_mod_cast hK0
  have w021016 : |μ' - μ| ≤ h * Real.exp ((w889942 h η μ + 1) * η) - h * Real.exp (w889942 h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, w455385.1, w455385.2]
  have w333829 : η ≤ β₀ := by nlinarith
  have w491383 : (w889942 h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have w629255 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have w185869 : Real.exp (w889942 h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 w491383
  have w730263 : h * Real.exp ((w889942 h η μ + 1) * η) - h * Real.exp (w889942 h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((w889942 h η μ + 1) * η) = Real.exp (w889942 h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have w458178 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (w889942 h η μ * η) * Real.exp η) - h * Real.exp (w889942 h η μ * η)
        = h * Real.exp (w889942 h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (w185869.trans w629255) hh.le) he1 w458178 (by nlinarith)
  have hρ : |w047857.w687699 r i| ≤ (r : ℝ) / 2 := by
    unfold w047857.w687699
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have w802658 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i)
        = -(2 / (3 * h)) * (μ' - μ) * w047857.w687699 r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(w599257 (n := k) f h η r h β i j μ' : ℝ) - w599257 (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg w055743]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have w107972 : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have w371724 : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * w047857.w687699 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i)| * 1 :=
          mul_le_mul hmax hb1 w055743 (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w021016.trans w730263) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact w107972
      _ ≤ 34 * k * η := by nlinarith
  have w741553 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 w282593
      linarith
  have w795422 : (D : ℝ) * (w599257 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((w599257 (n := k) f h η r h β i j μ' : ℝ) - w599257 (n := k) f h η r h β i j μ) := by ring
  rw [w795422, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(w599257 (n := k) f h η r h β i j μ' : ℝ) - w599257 (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem w075028 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (w713276 : w599257 (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, w112868⟩ := w793619 f w054873 β i w713276
  have hmem := w266656 hh hη hμ
  have w284902 : (0 : ℝ) ≤ (w889942 h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (w889942 h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 w112868) hh.le)

theorem w119915 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (w282593 : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ = 1) ∨
      (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (w599257 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (w599257 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' w610183 => w629090 w532320 α (w818507 f β i w610183 μ')
  have hle : ∀ j' μ', slice D (64 * k) (w599257 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [w192810 hμ]
    simp only [w189047.w225257]
    by_cases hlt : j < w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n (w889942 h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (w324335 _ hanti hle hj _).1 hlt μ (w266656 hh hη hμ).1 (w266656 hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : w599257 (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, w112868⟩ := w793619 f w054873 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (w889942 h η μ * η) < μ' → μ' ≤ h * Real.exp ((w889942 h η μ + 1) * η) →
            (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ' = 1 := fun w264725 => hlt ((w324335 _ hanti hle hj _).2 w264725)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : w889942 h η μ' = w889942 h η μ := w665392 hh hη h1 h2
        have hx' : (D : ℝ) * (w599257 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have w860464 : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (w599257 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left w860464
        have w573381 := w737873 f hβ₀ hh hη hr hk β i w282593 j hμ hμ' hK' hK0 w112868
        rw [abs_le] at w573381
        exact ⟨hpos, by linarith [w573381.1, w573381.2]⟩
  · right
    refine ⟨by simp [w189047.w321324, hμ], Or.inl ?_⟩
    have hs0 : w599257 (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (w793619 f w054873 β i h0).1
    simp [slice, hs0]

theorem w835062 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D) (n : ℕ) (w999132 : k ≤ n) (α : ℕ) :
    w699599 β₀ η k (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n) := by
  classical
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (w599257 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (w599257 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' w610183 => w629090 w532320 α (w818507 f β i w610183 μ')
  have hle : ∀ j' μ', slice D (64 * k) (w599257 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have w313712 : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have w713276 : w599257 (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, w112868⟩ := w793619 f w054873 β i w713276
    rw [w665392 hh hη hlt le_rfl] at hK0 w112868
    exact ⟨hjk, hK0, w112868⟩
  constructor
  · intro K
    unfold w538708
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (w313712 K j hj.2).1
  · intro K hK
    have w729378 : 0 < n := by omega
    have hpos : 0 < w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (w324335 _ hanti hle w729378 K).1 hpos
    exact ⟨(w313712 K 0 hP).2.1, (w313712 K 0 hP).2.2⟩

theorem w167470 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast w690539 _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have w713276 : w599257 (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact w075028 f w054873 hh hη β i w713276

theorem w566405 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D) (n : ℕ) (w999132 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) -
        (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (w167470 f w054873 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases w119915 f w054873 hβ₀ hh hη hr hk β i w282593 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem v812981 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D) (n : ℕ) (w999132 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have w220495 : ∀ α, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) ≤ (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases w119915 f w054873 hβ₀ hh hη hr hk β i w282593 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => w220495 α
    _ = ∑ α ∈ Finset.range D, (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (w599257 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (w167470 f w054873 hh hη β i D j μ)

end w230929

end w920300.v493898.w805593
