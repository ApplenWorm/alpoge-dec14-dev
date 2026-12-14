module
public import P.M86335

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal

namespace w883580.Field.w499380
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem w139598 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {w139207 : ℝ} (w354103 : 0 ≤ w139207) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ w139207) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * w025060 p (w883580.v036057 p fun μ => a m μ - c m μ) (w883580.v036057 p fun μ => min t μ.toNNReal) -
        2 * t * w139207 ≤
      w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) := by
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := w883580.v589840.w548934 (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have w037248 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with w082246
  have w532320 : 0 ≤ k := w037248.le
  have w846707 : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with w257869
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have w579870 : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have w600512 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [w257869]; linarith
  set f : ℝ → ℝ := fun μ => (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (w883580.v036057 p (fun μ => min t μ.toNNReal) μ : ℝ) with w388461
  set q : ℝ → ℝ := fun μ => (w883580.v036057 p (fun μ => a m μ - c m μ) μ : ℝ) *
    (w883580.v036057 p (fun μ => min t μ.toNNReal) μ : ℝ) with w072005
  set g : ℝ → ℝ := (Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with w799495
  have hpf : w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂w099946 p := by simp only [w025060, w388461]
  have hpq : w025060 p (w883580.v036057 p fun μ => a m μ - c m μ) (w883580.v036057 p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂w099946 p := by simp only [w025060, w072005]
  have w328243 : ∀ μ, (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [w769942.w410903, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ v383305 p := w743437 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [w388461, w883580.v036057, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [w328243 μ]
    · have hμ' : μ ∉ v383305 p := w743437 ▸ hμ
      simp only [w388461, w883580.v036057, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ v383305 p := w743437 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [w072005, w257869, w883580.v036057, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ v383305 p := w743437 ▸ hμ
      simp only [w072005, w883580.v036057, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min w846707 hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [w799495]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) w846707)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨w353163, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have w453312 : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ w037248] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have w247319 : g μ = 2 * t * μ := by
          simp only [w799495]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨w353163, hμB⟩, hμ⟩) _
        rw [w247319]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [w799495]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have w159613 : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (w099946 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ w159613
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min w846707 hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := w600512 μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 w532320
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have w751579 : Integrable q (w099946 p) := by
    refine Integrable.of_bound ((((hdm.mul w159613).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min w846707 hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w579870 μ) hm0)]
      exact mul_le_mul (w600512 μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (w099946 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * w139207)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [w799495]
    by_cases hμ : μ ∈ Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂w099946 p ≤ 2 * t * w139207 := by
    have w307406 : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ w713276 => by
      by_contra hc'
      exact w713276 (by
        simp only [w799495]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [w203020 w307406]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [w799495]
      by_cases hm : μ ∈ Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 w139207 := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ))) ≤ w139207 - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 w139207) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = w139207 - 0 := Real.volume_real_Icc_of_le w354103
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 w139207 ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂w099946 p ≤ ∫ μ, f μ ∂w099946 p :=
    integral_mono ((w751579.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (w751579.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end w883580.Field.w499380

namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T w139207 : ℝ}

theorem w822923 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : w849085 n a) (hc : w849085 n c) (w239411 : ∀ m μ, (a m μ : ℝ) ≤ w139207)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ w139207) :
    N.card * (t * v296260 p n c + ∑ m ∈ Finset.range n,
        w025060 p (w883580.v036057 p fun μ => a m μ - c m μ) (w883580.v036057 p fun μ => min t μ.toNNReal)) - 50 * w139207 ^ 2 * T ^ 2 ≤
      t * v296260 p n (w994188 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
          (w883580.v036057 p fun μ => min t μ.toNNReal) -
        3 * t * w188621 p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have w809222 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with w082246
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have w354103 : 0 ≤ w139207 := le_trans (a 0 0).2 (w239411 0 0)
  have w846707 : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ w139207) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := w328243 m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * v296260 p n c ≤ v296260 p n (w994188 N (fun _ => a) fun _ => c) := by
    refine w769942.w585347 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (w328243 m μ h0).2
  have w749115 : (t : ℝ) * (k * v296260 p n c) ≤ t * v296260 p n (w994188 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC w846707
  have hP : k * ∑ m ∈ Finset.range n,
        w025060 p (w883580.v036057 p fun μ => a m μ - c m μ) (w883580.v036057 p fun μ => min t μ.toNNReal) - 2 * n * t * w139207 ≤
      ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
        (w883580.v036057 p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * w025060 p (w883580.v036057 p fun μ => a m μ - c m μ) (w883580.v036057 p fun μ => min t μ.toNNReal) - 2 * t * w139207 ≤
          w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min t μ.toNNReal) :=
      fun m _ => w499380.w139598 N hW ha hc m (hca m) hk w354103 t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have w800614 : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w517172 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : w188621 p n N (fun _ => a) (fun _ => c) ≤ k * w139207 * T := by
    have h1 : ∀ m ∈ Finset.range n, w254600 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) ≤
        k * w139207 * Real.log p :=
      fun m _ => w769942.w418137 N hW m (hca m) hk (hd m) (fun μ => w239411 m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * w139207 * Real.log p) ≤ k * w139207 * T := by
      have : 0 ≤ k * w139207 := by positivity
      nlinarith
    simp only [w188621]
    linarith
  have hG' : 3 * t * w188621 p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * w139207 ^ 2 * T := by
    have w053627 : 0 < k - 2 := by linarith
    rw [div_le_iff₀ w053627]
    have h1 : 3 * (t : ℝ) * w188621 p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * w139207 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * w139207 ≤ w139207 ^ 2 := by nlinarith
    have w404670 : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * w139207 * T) ≤ 9 * w139207 ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * w139207 * T) = 3 * k * T * (t * w139207) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * w139207) ≤ 3 * k * T * w139207 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * w139207 ^ 2 ≤ 9 * w139207 ^ 2 * T * (k - 2) := by
        have : 0 ≤ w139207 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * w139207 ≤ 4 * w139207 ^ 2 * T := by
    have h1 : (t : ℝ) * w139207 ≤ w139207 ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * w139207) ≤ 2 * n * w139207 ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * w139207 ^ 2 ≤ 2 * (2 * T) * w139207 ^ 2 := by
      have : 0 ≤ w139207 ^ 2 := by positivity
      nlinarith
    nlinarith
  have w414016 : 13 * w139207 ^ 2 * T ≤ 50 * w139207 ^ 2 * T ^ 2 := by
    have : 0 ≤ w139207 ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end w883580.Field
