module
public import P.M77087
public import P.M13756

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w630868 (k : ℕ) (s : Set ℝ) (f : ℝ → ℝ≥0) :
    w734125 k (s.indicator f) = s.indicator (w734125 k f) := by
  funext μ
  by_cases h : μ ∈ s
  · simp [w734125, Set.indicator_of_mem h]
  · simp [w734125, Set.indicator_of_notMem h]

theorem w489255 (p : ℕ) (γ : ℝ → ℝ≥0) (c : ℝ≥0) : v036057 p (fun μ => γ μ / c) = c⁻¹ • v036057 p γ := by
  funext μ
  by_cases h : μ ∈ w357961.w560388.v383305 p
  · simp [v036057, Set.indicator_of_mem h, div_eq_inv_mul]
  · simp [v036057, Set.indicator_of_notMem h]

theorem w625221 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (w734125 k f) := by
  unfold w734125
  exact (hf.sub (measurable_real_toNNReal.div_const _)).max (hf.div_const _)

theorem w858781 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : w734125 k f μ ≤ f μ :=
  max_le tsub_le_self (NNReal.half_le_self _)

theorem w942050 {k : ℕ} {f : ℝ → ℝ≥0} {μ : ℝ} (h : f μ = 0) : w734125 k f μ = 0 :=
  le_antisymm (h ▸ w858781 k f μ) bot_le

theorem w871100 {p : ℕ} {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    w485894 p γ :=
  ⟨hγ, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB μ⟩⟩

theorem w873038 {p : ℕ} (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0}
    (hγ : Measurable γ) : Measurable (v036057 p γ) := by
  unfold v036057
  rw [w743437]
  exact hγ.indicator measurableSet_Ioo

theorem w003645 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {l : ℝ} (w718564 : ∀ μ, (γ μ : ℝ) ≤ l)
    (hsupp : ∀ μ, γ μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) : Integrable fun μ => (γ μ : ℝ) := by
  have hon : IntegrableOn (fun μ => (γ μ : ℝ)) (Set.Icc 1 (2 * l)) := by
    refine Measure.integrableOn_of_bounded (M := l) (by simp) hγ.coe_nnreal_real.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using w718564 μ
  refine hon.integrable_of_forall_notMem_eq_zero fun μ hμ => ?_
  by_contra h
  exact hμ (hsupp μ fun h0 => h (by simp [h0]))

theorem w395089 {p : ℕ} (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) (k : ℕ) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l))
    (w159769 : 2 * l < p) :
    ∫ μ in Set.Ico (1 : ℝ) p, (2 * (w734125 k (v036057 p f) μ : ℝ) - v036057 p f μ) =
      2 * (∫ μ, (w734125 k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
  have hfi : Integrable fun μ => (f μ : ℝ) := w003645 hf hfl hsupp
  have w429416 : Integrable fun μ => (w734125 k f μ : ℝ) :=
    w003645 (w625221 k hf) (fun μ => le_trans (by exact_mod_cast w858781 k f μ) (hfl μ))
      fun μ h => hsupp μ fun h0 => h (w942050 h0)
  calc ∫ μ in Set.Ico (1 : ℝ) p, (2 * (w734125 k (v036057 p f) μ : ℝ) - v036057 p f μ)
      = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (w734125 k (v036057 p f) μ : ℝ) - v036057 p f μ) :=
        setIntegral_congr_set Ioo_ae_eq_Ico.symm
    _ = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (w734125 k f μ : ℝ) - f μ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
        simp only [v036057, w743437, w630868, Set.indicator_of_mem hμ]
    _ = ∫ μ in Set.Icc (1 : ℝ) p, (2 * (w734125 k f μ : ℝ) - f μ) := setIntegral_congr_set Ioo_ae_eq_Icc
    _ = ∫ μ, (2 * (w734125 k f μ : ℝ) - f μ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => ?_
        have h0 : f μ = 0 := by
          by_contra h
          obtain ⟨h1, h2⟩ := hsupp μ h
          exact hμ ⟨h1, by linarith⟩
        simp [h0, w942050 h0]
    _ = 2 * (∫ μ, (w734125 k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
        rw [integral_sub (w429416.const_mul 2) hfi, integral_const_mul]

theorem w095661 {p : ℕ} (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) :
    ∫ μ, (v036057 p f μ : ℝ) ^ 2 ∂w099946 p ≤ 4 * l ^ 2 := by
  have hF : ∀ μ, (v036057 p f μ : ℝ) ≤ f μ := fun μ => by
    unfold v036057
    exact_mod_cast Set.indicator_le_self _ _ μ
  unfold w099946
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hle : ∀ μ, (ENNReal.ofReal μ⁻¹).toReal • (v036057 p f μ : ℝ) ^ 2 ≤
      (Set.Icc 1 (2 * l)).indicator (fun _ => l) μ := by
    intro μ
    by_cases h0 : f μ = 0
    · have : (v036057 p f μ : ℝ) = 0 := le_antisymm (by simpa [h0] using hF μ) (NNReal.coe_nonneg _)
      rw [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by linarith) μ
    · have hμ := hsupp μ h0
      rw [Set.indicator_of_mem hμ]
      have hμ1 : (1 : ℝ) ≤ μ := hμ.1
      have hμ0 : 0 < μ := by linarith
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 hμ0.le), smul_eq_mul]
      have h1 : (v036057 p f μ : ℝ) ≤ μ := le_trans (hF μ) (hfμ μ hμ0.le)
      have h2 : (v036057 p f μ : ℝ) ≤ l := le_trans (hF μ) (hfl μ)
      have h3 : 0 ≤ (v036057 p f μ : ℝ) := NNReal.coe_nonneg _
      rw [inv_mul_le_iff₀ hμ0]
      nlinarith
  have hint : Integrable ((Set.Icc 1 (2 * l)).indicator fun _ => l)
      ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))) := by
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    refine Measure.integrableOn_of_bounded (M := l) ?_ aestronglyMeasurable_const ?_
    · exact ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp))
    · exact Filter.Eventually.of_forall fun _ => by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ l)]
  calc ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • (v036057 p f μ : ℝ) ^ 2
      ≤ ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc 1 (2 * l)).indicator (fun _ => l) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
          (Filter.Eventually.of_forall hle)
    _ = ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))).real (Set.Icc 1 (2 * l)) • l :=
        integral_indicator_const _ measurableSet_Icc
    _ ≤ (2 * l) * l := by
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have h1 : ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))).real (Set.Icc 1 (2 * l)) ≤
            (volume : Measure ℝ).real (Set.Icc 1 (2 * l)) :=
          ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
        rw [Real.volume_real_Icc] at h1
        have : max (2 * l - 1) 0 ≤ 2 * l := max_le (by linarith) (by linarith)
        linarith
    _ ≤ 4 * l ^ 2 := by nlinarith

end w883580
