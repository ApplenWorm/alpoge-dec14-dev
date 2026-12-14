module
public import P.M12837

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem w629307 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : w584984 p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w868153 (U q.2)) (w868153 (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
  have : IsFiniteMeasure (w099946 p) := by
    constructor
    unfold w099946
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
          setLIntegral_mono' measurableSet_Ico fun a ha => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
      _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ico]
  obtain ⟨w262958, w563258, hUc, w623420, -⟩ := hU
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => hUc ▸ Set.subset_iUnion U i
  have w313145 : ∀ i, ∃ M : ℝ, ∀ μ ∈ U i, 0 < μ ∧ μ ≤ M := by
    intro i
    obtain ⟨lo, hlo, hsub⟩ := w623420 i
    exact ⟨(1 + δ') * lo, fun μ hμ => ⟨lt_of_lt_of_le hlo (hsub hμ).1, (hsub hμ).2⟩⟩
  obtain ⟨w106705, ⟨w418024, hBA⟩, -, -⟩ := hA
  obtain ⟨w906346, ⟨w748115, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (w099946 p) := by
    intro m i
    obtain ⟨M, hM⟩ := w313145 i
    refine (integrable_const (((w418024 : ℝ) + w748115) * M)).mono'
      (((w106705 m).coe_nnreal_real.sub (w906346 m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (w262958 i) fun μ hμ => ?_)
    obtain ⟨hμ0, w724914⟩ := hM μ hμ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ0]
    have h1 : |(A m μ : ℝ) - C m μ| ≤ (w418024 : ℝ) + w748115 := by
      rw [abs_le]
      have a1 : (A m μ : ℝ) ≤ w418024 := NNReal.coe_le_coe.2 (hBA m μ)
      have a2 : (C m μ : ℝ) ≤ w748115 := NNReal.coe_le_coe.2 (hBC m μ)
      have a3 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have w560602 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      constructor <;> linarith
    exact mul_le_mul h1 w724914 hμ0.le (by positivity)
  have w347990 : ∀ m ∈ Finset.range n, ∀ i, (w781501 n U A C m i : ℝ) * w025060 p (w868153 (U i)) (w868153 (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold w025060
    rw [← integral_const_mul, ← integral_indicator (w262958 i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (w262958 i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos := ((w313145 i).choose_spec μ hμ).1
        rw [Set.indicator_of_mem hμ]
        simp only [w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (w781501 n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (w989140 (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (w781501 n U A C m i : ℝ) * (μ * μ) = (w781501 n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [w868153, Set.indicator_of_notMem hμ]
  calc ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w868153 (U q.2)) (w868153 (U q.2))
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ∫ μ in U q.2, ((A q.1 μ : ℝ) - C q.1 μ) * μ ∂w099946 p :=
        Finset.sum_le_sum fun q hq => w347990 q.1 (Finset.mem_product.1 hq).1 q.2
    _ = ∑ m ∈ Finset.range n, ∑ i, ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := Finset.sum_product _ _ _
    _ = ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← integral_iUnion_fintype w262958 w563258 fun i => hgi m i, hUc]

end w883580.Cone.w307353
