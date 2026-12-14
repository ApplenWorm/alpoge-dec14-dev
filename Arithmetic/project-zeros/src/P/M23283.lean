module

public import P.M67794
public import P.M23841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w394665.w274764
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

theorem w082735 (P : w189047) (h η : ℝ) (j : ℕ) : Measurable (w189047.w321324 P h η j) := by
  unfold w189047.w321324
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem w713203 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> simp

theorem w645335 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η (j + 1) μ ≤ w189047.w321324 (w189047.w225257 g) h η j μ := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> first | omega | simp

theorem w296792 (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η j μ = 0 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem w032846 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    w183593 (n := n) f h η t j μ = ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f t k - k') h η j μ := by
  simp [w183593, Finset.sum_apply]

theorem w177219 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    w183593 (n := n) f h η t j μ ≤ n := by
  rw [w032846]
  calc ∑ k' : Fin n, w189047.w321324 (w189047.w225257 fun k => f t k - k') h η j μ
      ≤ ∑ w748409 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => w713203 _ _ _ _ _
    _ = n := by simp

theorem w593869 {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (w054873 : w699599 β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (w713276 : w826752 f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold w826752 w189047.w321324 w189047.w225257 at w713276
  split_ifs at w713276 with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (w054873.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have w911673 : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at w911673
    linarith
  · simp at w713276
  · simp at w713276

theorem w460826 (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (w491374 : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w920300.w047857.w687699 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have w802658 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold w920300.w047857.w687699
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 w802658),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem w439872 {ω : v052466} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : w883580.w356041)
    (hw : w875043 ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    w849085 n (w599257 (n := k) f h η r h β i) ∧ ∀ m μ, (w599257 (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, w999132, w054873, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, w826752 f h η β j μ ≤ 1 := fun j μ => w713203 _ _ _ _ _
  have hbound : ∀ m μ, w599257 (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold w599257 w604572
    have hc := w177219 (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w920300.w047857.w687699 r i).toNNReal * w826752 f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : w826752 f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, w491374⟩ := w593869 hh hη β (w054873 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (w460826 r i hh hμ w491374) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold w599257 w604572
    have w672386 : Measurable (w183593 (n := k) f h η β.1 m) := by
      have : w183593 (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, w189047.w321324 (w189047.w225257 fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact w032846 _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => w082735 _ _ _ _
    have w367314 : Measurable (w826752 f h η β m) := w082735 _ _ _ _
    have w734129 : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w920300.w047857.w687699 r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact w672386.add (w734129.mul w367314)
  · unfold w599257 w604572
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (w645335 _ _ _ _ _) (zero_le))
    rw [w032846, w032846]
    exact Finset.sum_le_sum fun _ _ => w645335 _ _ _ _ _
  · funext μ
    unfold w599257 w604572
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((w054873 β.1).1 t) (le_trans w999132 hm))
    have w055743 : w826752 f h η β m μ = 0 := w296792 _ _ _ (hz _) _
    have hc0 : w183593 (n := k) f h η β.1 m μ = 0 := by
      rw [w032846]
      exact Finset.sum_eq_zero fun c _ => w296792 _ _ _ (hz c) _
    simp [w055743, hc0]
  · have := hbound m μ
    have h' : (w599257 (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem w733245 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    w849085 n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, w579418⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, w579418 m hm']

end w920300.v493898.w394665.w274764
