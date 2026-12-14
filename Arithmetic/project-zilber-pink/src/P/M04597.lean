module

public import P.M53389
public import P.M90746
import P.M70446
import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w515790
open w357961 w357961.w080701 w903466 w904492

section w263960

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem w120926 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.w518974 k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.w518974 k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.w518974 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.w518974, h], by simpa [Cone.w518974, h] using hhi, by simp [Cone.w518974, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨w573652, w491374⟩, h2, -⟩ := w328243 m μ hd
    have hμ : 0 < μ := hlo.trans_le w573652
    have ht : (Cone.w518974 k a c m μ : ℝ) = μ / k := by
      simp only [Cone.w518974, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right w491374 hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem w394064 (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    w849085 n (a - Cone.w518974 k a c) ∧ w849085 n (c + Cone.w518974 k a c) := by
  have htc : ∀ m μ, Cone.w518974 k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (w120926 hk hlo hlh w328243 m μ).1
    exact_mod_cast this
  have w082701 : ∀ m, Measurable (Cone.w518974 k a c m) := fun m => by
    unfold Cone.w518974
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have w579418 : ∀ m, n ≤ m → Cone.w518974 k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.w518974, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (w082701 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (w082701 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.w518974 k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.w518974 k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, w579418 m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.w518974 k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.w518974 k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, w579418 m hm]

end w263960


section Integrals

open MeasureTheory

private theorem w898821 {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂w080701.w099946 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : w080701.w099946 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem w472269 {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (w080701.w099946 p) := by
  have := w357961.w560388.w478601.w059650 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem w681053 {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (w080701.w099946 p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine w472269 (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section w263960

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem w703268 (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    w357961.w560388.w025060 p (w883580.v036057 p f) (w883580.v036057 p f) + w357961.w560388.w025060 p (w883580.v036057 p g) (w883580.v036057 p g) -
        2 / k * ∫ μ in w357961.w560388.v383305 p, ((f μ : ℝ) - g μ) ≤
      w357961.w560388.w025060 p (w883580.v036057 p (f - t)) (w883580.v036057 p (f - t)) +
        w357961.w560388.w025060 p (w883580.v036057 p (g + t)) (w883580.v036057 p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have w469651 : ∀ h : ℝ → ℝ≥0, w883580.v036057 p h = I.indicator h := fun h => by simp only [w883580.v036057, w743437, hI]
  have w669565 : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have w053551 : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have w425106 : ∫ μ, q μ ∂w080701.w099946 p = 1 / k * ∫ μ in w357961.w560388.v383305 p, ((f μ : ℝ) - g μ) := by
    rw [w898821, w743437, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases w590971 : μ ∈ I
      · rw [hq, Set.indicator_of_mem w590971, Set.indicator_of_mem w590971, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem w590971, Set.indicator_of_notMem w590971, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (w080701.w099946 p) := by
    refine w472269 ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (w669565 μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast w053551 μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have w768789 := w681053 (p := p) hIm hf hfB
  have w882648 := w681053 (p := p) hIm hg fun μ => (w053551 μ).trans (hfB μ)
  have w316771 := w681053 (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have w206984 := w681053 (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in w357961.w560388.v383305 p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂w080701.w099946 p := by
    rw [w425106]; ring
  have hsub := integral_sub (μ := w080701.w099946 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (w768789.add w882648) (iq.const_mul 2)
  have w081924 := integral_add (μ := w080701.w099946 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) w768789 w882648
  have w183246 := integral_add (μ := w080701.w099946 p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) w316771 w206984
  have w009678 := integral_const_mul (μ := w080701.w099946 p) (2 : ℝ) q
  have hmono := integral_mono (μ := w080701.w099946 p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((w768789.add w882648).sub (iq.const_mul 2)) (w316771.add w206984) (fun μ => ?_)
  · unfold w357961.w560388.w025060
    simp only [w469651]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (w669565 μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem w818887 (hW : w356041) (hk : 0 < k) (hlo : 0 < lo) (ha : w849085 n a)
    (hc : w849085 n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (w328243 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.v376252 p n a a + Cone.v376252 p n c c - 2 / k * w517651 p n a c ≤
      Cone.v376252 p n (a - Cone.w518974 k a c) (a - Cone.w518974 k a c) +
        Cone.v376252 p n (c + Cone.w518974 k a c) (c + Cone.w518974 k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have w621794 : ∀ m μ, (Cone.w518974 k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.w518974 k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have w681963 : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have w846707 : Cone.w518974 k a c m μ = 0 :=  by simp [Cone.w518974, he]
      rw [w846707, w681963, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have w713276 : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨w573652, -⟩, h2, -⟩ := w328243 m μ w713276
      have hμ : 0 < μ := lt_of_lt_of_le hlo w573652
      have ht : (Cone.w518974 k a c m μ : ℝ) = μ / k := by
        have w038255 : Cone.w518974 k a c m μ = μ.toNNReal / k := by simp [Cone.w518974, he]
        rw [w038255, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) w306636.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.w518974 k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.v376252 w517651
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => w703268 (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (w621794 m μ).1) (fun μ => (w621794 m μ).2)

end w263960


private theorem w966305 {p : ℕ} [Fact p.Prime] : (w099946 p).real Set.univ = Real.log p := by
  have h1 : (w099946 p).real Set.univ = ((w099946 p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have w463900 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, w910652.w134305, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal w463900]

theorem w736066 {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.w521941 p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := w357961.w560388.w478601.w059650 (p := p)
  have hi : ∀ i, w560388.w629832 p (w883580.v036057 p (f i)) (w883580.v036057 p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂w099946 p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, w966305]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(w883580.v036057 p (f i) μ : ℝ) - w883580.v036057 p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ w357961.w560388.v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [w883580.v036057, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.w521941 p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end w883580.w515790
