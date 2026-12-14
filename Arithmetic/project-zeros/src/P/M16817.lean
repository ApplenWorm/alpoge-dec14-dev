module

public import P.M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w279984.w103167

open w920300 w920300.v493898

private theorem w085825 (P : w189047) (h η : ℝ) (j : ℕ) : Measurable (w189047.w321324 P h η j) := by
  unfold w189047.w321324
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem w530004 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> simp

private theorem w246944 {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem w827773 {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem w885682 {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem w792569 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w599257 (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, w826752 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * w047857.w687699 r i).toNNReal * w826752 f 1 η β j μ := by
  simp only [w599257, w604572, w183593, w826752, Finset.sum_apply]

private theorem w565687 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (w599257 (n := n) f 1 η r 1 β i j) := by
  rw [show w599257 (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, w826752 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * w047857.w687699 r i).toNNReal * w826752 f 1 η β j μ from
    funext (w792569 f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => w085825 _ _ _ _).add
    (Measurable.mul ?_ (w085825 _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem w465189 {β₀ : ℝ} (w183792 : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem w771419 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (w054873 : ∀ t, w699599 β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : w826752 f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold w826752 w189047.w321324 at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold w189047.w225257 at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have w713276 : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((w054873 β.1).2 _ w713276).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem w145849 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (v153280 n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (w989617 : μ ≤ 3 / 2) :
    (w599257 (n := n) f 1 η (v153280 n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [w792569, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (w826752 f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ w748409 : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast w530004 _ _ _ _ _
      _ = n := by simp
  have h2 : (w826752 f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast w530004 _ _ _ _ _
  have h3 : 0 ≤ (w826752 f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : w047857.w687699 (v153280 n) i ≤ (v153280 n : ℝ) / 2 := by
    unfold w047857.w687699
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have w846707 : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have w038255 : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (v153280 n : ℝ) / 2 := by positivity
  have hc : max ((v153280 n : ℝ) / 2 + (1 - 2 / 3 * μ) * w047857.w687699 (v153280 n) i) 0 ≤ v153280 n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * w047857.w687699 (v153280 n) i ≤ (1 - 2 / 3 * μ) * ((v153280 n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ w846707
    nlinarith
  have w227885 : (v153280 n : ℝ) = 50 * n := by unfold v153280; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem w548560 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (w054873 : ∀ t, w699599 β₀ η n (f t))
    (hn : 1 ≤ n) (w183792 : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (w826752 f 1 η β j μ : ℝ) / 1) +
        (v153280 n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (w826752 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w143865 : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact w246944 ha hb _ _
  have w577920 : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (w826752 f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (w085825 _ _ _ _) fun μ => w530004 _ _ _ _ _
  have w939158 : ∀ (i : Fin (v153280 n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (w827773 (w565687 f η _ β i j) α) fun μ => w885682 _ _ _ _
  have hsupp : ∀ j' μ, w826752 f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := w771419 f w054873 hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (w771419 f w054873 hη β j' μ h0).1] at this
    linarith [w465189 w183792]
  have w167635 : Set.EqOn
      (fun μ => ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) * ((w826752 f 1 η β j μ : ℝ) / 1) +
        (v153280 n + 1) * ∑ k' : Fin n, (w826752 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have w989617 : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact w465189 w183792)
    simp only [div_one]
    have hK : ∀ i : Fin (v153280 n + 1), (w599257 (n := n) f 1 η (v153280 n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (w145849 f η β i j hμ1 w989617).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => w104968 w143865 _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (v153280 n + 1), (w599257 (n := n) f 1 η (v153280 n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (v153280 n + 1), ((v153280 n - i : ℕ) : ℝ)) * (w826752 f 1 η β j μ : ℝ) +
          (v153280 n + 1) * ∑ k' : Fin n, (w826752 f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, w141736 f (v153280 n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [w305071, w631223, w183593, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [w826752]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (v153280 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (w599257 (n := n) f 1 η (v153280 n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => w939158 i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => w939158 i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc w167635]
  clear e1 w167635 w939158 hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((w577920 β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => w577920 _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => w577920 _]

theorem w467079 {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end w920300.v493898.w279984.w103167
