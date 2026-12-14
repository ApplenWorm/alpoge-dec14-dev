module
public import P.M63198
public import P.M38376

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580
namespace w742362

theorem w748084 {F : ℤ → ℝ} {lo b c hi : ℤ} (hbc : b < c) (w613870 : c ≤ hi)
    (w302168 : ∀ t, t < lo → F t = 0) (w573894 : ∀ t, hi ≤ t → F t = 0) (h1 : ∀ t, b ≤ t → t < c → F t = 1)
    (hmono : MonotoneOn F (Set.Iic (c - 1))) (hanti : AntitoneOn F (Set.Ici b)) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ∃ p q : ℤ, lo ≤ p ∧ p ≤ b ∧ c ≤ q ∧ q ≤ hi ∧ ∀ t, (y ≤ F t ↔ p ≤ t ∧ t < q) := by
  classical
  have w172889 : y ≤ F b := by rw [h1 b le_rfl hbc]; exact hy1
  have w462792 : F hi < y := by rw [w573894 hi le_rfl]; exact hy
  obtain ⟨p, hp, w269587⟩ := Int.exists_least_of_bdd (P := fun z => y ≤ F z)
    ⟨lo, fun z hz => by
      by_contra hh
      push Not at hh
      have := w302168 z hh
      linarith⟩ ⟨b, w172889⟩
  obtain ⟨q, hq, w286472⟩ := Int.exists_least_of_bdd (P := fun z => b ≤ z ∧ F z < y)
    ⟨b, fun z hz => hz.1⟩ ⟨hi, by omega, w462792⟩
  have hpb : p ≤ b := w269587 b w172889
  have w841039 : lo ≤ p := by
    by_contra hh
    push Not at hh
    have := w302168 p hh
    linarith
  have w173639 : c ≤ q := by
    by_contra hh
    push Not at hh
    have := h1 q hq.1 hh
    linarith [hq.2]
  have w564215 : q ≤ hi := w286472 hi ⟨by omega, w462792⟩
  refine ⟨p, q, w841039, hpb, w173639, w564215, fun t => ⟨fun ht => ⟨w269587 t ht, ?_⟩, fun ht => ?_⟩⟩
  · by_contra hh
    push Not at hh
    have := hanti (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 (le_trans hq.1 hh)) hh
    linarith [hq.2]
  · by_cases w802162 : t ≤ b
    · have := hmono (Set.mem_Iic.2 (by omega : p ≤ c - 1)) (Set.mem_Iic.2 (by omega : t ≤ c - 1)) ht.1
      linarith
    · push Not at w802162
      by_contra hh
      push Not at hh
      have := w286472 t ⟨w802162.le, hh⟩
      omega

theorem w533366 {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have hu0 : 0 < u := lt_of_lt_of_le hβ hu
  have hx : 0 ≤ Real.log (u / β) / η :=
    div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le
  have h1 := Nat.le_ceil (Real.log (u / β) / η)
  have h2 := Nat.ceil_lt_add_one hx
  set i := ⌈Real.log (u / β) / η⌉₊
  have e1 : Real.log (u / β) ≤ i * η := by rwa [div_le_iff₀ hη] at h1
  have e2 : (i : ℝ) * η < Real.log (u / β) + η := by
    have := mul_lt_mul_of_pos_right h2 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  constructor
  · have := Real.exp_le_exp.2 e1
    rw [Real.exp_log (div_pos hu0 hβ), div_le_iff₀ hβ] at this
    linarith
  · have := Real.exp_lt_exp.2 e2
    rw [Real.exp_add, Real.exp_log (div_pos hu0 hβ)] at this
    calc β * Real.exp (i * η) < β * (u / β * Real.exp η) := mul_lt_mul_of_pos_left this hβ
      _ = u * Real.exp η := by field_simp

theorem w361120 {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (w573381 : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * Real.exp (K * η)) : ⌈Real.log (v / β) / η⌉₊ ≤ K := by
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hη, Real.log_le_iff_le_exp (div_pos w573381 hβ), div_le_iff₀ hβ]
  linarith

theorem w953193 {β u v η : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) (hη : 0 < η) :
    ⌈Real.log (u / β) / η⌉₊ ≤ ⌈Real.log (v / β) / η⌉₊ :=
  Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hu hβ) (div_le_div_of_nonneg_right huv hβ.le)) hη.le)

theorem w641152 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (w725566 e η h β j₁ j₂) := by
  unfold w725566
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (w879150 e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

theorem w570489 (A α : ℕ) : Continuous (v117186 A α) := by
  unfold v117186
  fun_prop

theorem w440569 (A α : ℕ) (x : ℝ) : v117186 A α x ≤ 1 := min_le_left _ _

theorem w453870 (A k : ℕ) : v117186 A k 0 = 0 := by
  unfold v117186
  rw [mul_zero, zero_sub, max_eq_right (by simp : -(k : ℝ) ≤ 0)]
  simp

theorem w302586 (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  rw [Set.indicator_apply]
  simp only [Set.mem_Icc]
  split_ifs <;> simp

end w742362
end w883580
