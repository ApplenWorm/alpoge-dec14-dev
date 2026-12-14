module

public import P.M69870
public import P.M65303
public import P.M90746
public import P.M04327
public import P.M84783
public import P.M29024

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w769942
open w357961 w357961.w080701 w357961.w560388 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open w883580.Cone in
theorem w410903 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [w441589, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open w883580.Cone in
theorem w235134 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [w410903]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have w532320 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have w159613 : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [w159613]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have w159613 : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [w159613]
    have w453312 : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ w532320] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open w883580.Cone w357961.w560388 MeasureTheory in
theorem w850373 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in v383305 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min hi.toNNReal μ.toNNReal) := by
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := w883580.v589840.w548934 (p := p)
  have w094699 : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with w082246
  have w532320 : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with w257869
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have w579870 : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have w600512 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [w257869]; linarith
  set f : ℝ → ℝ := fun μ => (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (w883580.v036057 p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with w388461
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with w414081
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with w819829
  have w589142 : w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂w099946 p := by
    simp only [w025060, w388461]
  have w328243 : ∀ μ, 0 < μ → (w441589 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [w410903, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ v383305 p := w743437 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [w388461, w883580.v036057, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ w094699.le, Real.coe_toNNReal _ hμ0.le]
      rw [w328243 μ hμ0]
    · have hμ' : μ ∉ v383305 p := w743437 ▸ hμ
      simp only [w388461, w883580.v036057, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have w162088 : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (w235134 N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [w328243 μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (w235134 N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [w328243 μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [w819829]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [w414081, Set.indicator_of_mem hμ]
      exact h2
    · simp only [w414081, w819829, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have w485002 : Integrable g1 (w099946 p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [w414081]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := w579870 μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := w600512 μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this w532320
      have h2 : 0 ≤ k * d μ := mul_nonneg w532320 (w579870 μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have w497208 : Integrable g2 (w099946 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [w819829]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (w099946 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min w094699.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := w162088 μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (w600512 μ) w532320
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have w939599 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [w414081]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂w099946 p = k * ∫ μ in v383305 p, d μ := by
    rw [w203020 w939599]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [w414081]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), w743437,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂w099946 p ≤ 2 * hi ^ 2 := by
    have w159865 : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [w819829]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [w203020 w159865]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [w819829]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in v383305 p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂w099946 p - ∫ μ, g2 μ ∂w099946 p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂w099946 p := (integral_sub w485002 w497208).symm
    _ ≤ ∫ μ, f μ ∂w099946 p := integral_mono (w485002.sub w497208) hfi fun μ => hfg μ
    _ = _ := w589142.symm

open w883580.Cone w357961.w560388 MeasureTheory in
theorem w418137 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi w139207 : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (w536209 : ∀ μ, (a m μ : ℝ) ≤ w139207) :
    w254600 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) ≤ N.card * w139207 * Real.log p := by
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := w883580.v589840.w548934 (p := p)
  have w354103 : 0 ≤ w139207 := le_trans (a m 0).2 (w536209 0)
  have w167635 : ∀ μ, (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * w139207 := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ v383305 p := w743437 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [w883580.v036057, Set.indicator_of_mem hμ']
      have h1 := (w235134 N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ w139207 := by
        have := w536209 μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * w139207 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ v383305 p := w743437 ▸ hμ
      rw [w883580.v036057, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc w254600 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * w139207 : ℝ) ∂w099946 p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall w167635)
    _ = N.card * w139207 * Real.log p := by
        rw [integral_const, smul_eq_mul, w883580.v589840.w955577]; ring

open w883580.Cone w357961.w560388 MeasureTheory in
theorem w585347 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * v296260 p n c ≤ v296260 p n (w994188 N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := w943350 (N := N) hW ha hc hac hk hd
  have w659589 : w849085 n (w994188 N (fun _ => a) fun _ => c) :=
    w156049 hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.v296260, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [w254600]
  rw [← integral_const_mul]
  refine integral_mono ((w698045 (w039053 hc i).1).const_mul _) (w698045 (w039053 w659589 i).1) fun μ => ?_
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ w518974 N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

open Classical w883580.Cone w357961.w560388 in
theorem w718890 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) :
    2 * N.card * (hi * w659544 p n (fun b' : σ₁ => b (some (.inr b'))) + w517651 p n (b none) (b (some (.inr j)))) -
        100 * w139207 ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * v296260 p n (w994188 N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (w883580.v036057 p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), v296260 p n (b (some (.inr b'))) -
          3 * hi.toNNReal * w188621 p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with w692773
  set c := b (some (.inr j)) with w839225
  have ha := hb none
  have hc := hb (some (.inr j))
  have w094699 : 0 < hi := lt_of_lt_of_le hlo hlh
  have w354103 : 0 ≤ w139207 := le_trans w094699.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w094699.le
  rw [ht]
  have w809222 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with w082246
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := w328243
  have hC : k * v296260 p n c ≤ v296260 p n (w994188 N (fun _ => a) fun _ => c) := by
    refine w585347 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (w328243 m μ h0).2
  have hP : k * w517651 p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m))
        (w883580.v036057 p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in v383305 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        w025060 p (w883580.v036057 p (w441589 N ((fun _ => a) - fun _ => c) m)) (w883580.v036057 p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => w850373 N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [w517651]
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
      fun m _ => w418137 N hW m (hca m) hk (hd m) (fun μ => w536209 none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * w139207 * Real.log p) ≤ k * w139207 * T := by
      have : 0 ≤ k * w139207 := by positivity
      nlinarith
    simp only [w188621]
    linarith
  have hG' : 3 * hi * w188621 p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * w139207 ^ 2 * T := by
    have w053627 : 0 < k - 2 := by linarith
    rw [div_le_iff₀ w053627]
    have h1 : 3 * hi * w188621 p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * w139207 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * w139207 ≤ w139207 ^ 2 := by nlinarith
    have w404670 : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * w139207 * T) ≤ 9 * w139207 ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * w139207 * T) = 3 * k * T * (hi * w139207) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * w139207) ≤ 3 * k * T * w139207 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * w139207 ^ 2 ≤ 9 * w139207 ^ 2 * T * (k - 2) := by
        have : 0 ≤ w139207 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : w659544 p n (fun b' : σ₁ => b (some (.inr b'))) =
      v296260 p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), v296260 p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', w659544, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have w351366 : 4 * n * hi ^ 2 + 18 * w139207 ^ 2 * T ≤ 100 * w139207 ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ w139207 ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * w139207 ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : w139207 ^ 2 * T ≤ w139207 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have w906346 : hi * (k * v296260 p n c) ≤ hi * v296260 p n (w994188 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC w094699.le
  nlinarith

end w883580.w769942
