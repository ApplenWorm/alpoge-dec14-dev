module

public import P.M91130
public import P.M69944
public import P.M48164
public import P.M38826


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w358651.w095227

open w883580 w357961 w357961.w080701 w903466 w920300.v599355

theorem w428834 {g : w566519} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') : i = i' := by
  simp only [w883580.w566519.w158275, Set.mem_Ioc] at h h'
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.w890138.le)) g.w751549.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.w890138.le)) g.w751549.le
    linarith [h.1, h'.2]

theorem w792924 {g : w566519} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) (j : ℕ) :
    v359527.w501028 g f j μ = if j < f i then 1 else 0 := by
  simp only [v359527.w501028]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.w158275 b := fun hb' => hb (w428834 hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem w632389 {g : w566519} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) (j : ℕ) :
    v359527.w501028 g f j μ = 0 := by
  simp only [v359527.w501028]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem w572085 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ w202795 : ℕ)
    (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) :
    w883580.w849085 n (v359527.w501028 (w539914 h η hh hη w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) ∧
      (w539914 h η hh hη w018422 i₀ w202795).w616240 (v359527.w501028 (w539914 h η hh hη w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) ∧
      (∀ j μ, (v359527.w501028 (w539914 h η hh hη w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (v359527.w501028 (w539914 h η hh hη w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) j μ ≠ 0 → (w539914 h η hh hη w018422 i₀ w202795).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (v359527.w501028 (w539914 h η hh hη w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (w539914 h η hh hη w018422 i₀ w202795).K, μ ∈ (w539914 h η hh hη w018422 i₀ w202795).w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      rw [w792924 _ hi w494011]
      split_ifs <;> simp
    · push_neg at hμ
      rw [w632389 _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => w632389 _ hμ j⟩, hle, fun j μ w713276 => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (w539914 h η hh hη w018422 i₀ w202795).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [w883580.w566519.w158275]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (w539914 h η hh hη w018422 i₀ w202795).K, μ ∈ (w539914 h η hh hη w018422 i₀ w202795).w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      rw [w792924 _ hi w494011, w792924 _ hi w494011]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [w632389 _ hμ, w632389 _ hμ]
  · funext μ
    simp only [v359527.w501028, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [w792924 _ hi hμ, w792924 _ hi hμ']
  · by_cases hμ : ∃ i < (w539914 h η hh hη w018422 i₀ w202795).K, μ ∈ (w539914 h η hh hη w018422 i₀ w202795).w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      simp only [w883580.w566519.w158275, Set.mem_Ioc] at w494011
      have hβ := (w539914 h η hh hη w018422 i₀ w202795).w751549
      have w458178 : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp w458178)) w494011.1
      · have w838541 : ((i : ℝ) + 1) ≤ ((i₀ + w202795 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp  ((i + 1) * η) ≤
            (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp (((i₀  + w202795 : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right w838541 hη.le)) hβ.le
        have h2 : (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp  (((i₀ + w202795 : ℕ) : ℝ) * η) = h * Real.exp (w202795 * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + w202795 : ℕ) : ℝ) * η) = h * Real.exp (w202795 * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have w779503 : (w202795 : ℝ) < Real.log 2 / η + 1 := by
          rw [w407437]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have w908825 : (w202795 : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right w779503 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have w206189 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have w317100 : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (w202795 : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (w202795 * η) < 3 := by
          calc Real.exp (w202795 * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (w202795 * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (w539914 h η hh hη w018422 i₀ w202795).β * Real.exp ((i + 1) * η) := w494011.2
        linarith
    · push_neg at hμ
      exact absurd (w632389 _ hμ j) w713276

end w920300.Base.w358651.w095227
