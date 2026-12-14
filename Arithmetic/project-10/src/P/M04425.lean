module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem w528439 {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {S : Set α} (hS : MeasurableSet S)
    {C : ι → Set α} (hC : ∀ i, MeasurableSet (C i)) (hCS : ∀ i, C i ⊆ S) (k : ℕ)
    (hk : ∀ᵐ x ∂μ, {i | x ∈ C i}.encard ≤ k) :
    ∑' i, ∫⁻ x in C i, f x ∂μ ≤ k * ∫⁻ x in S, f x ∂μ := by
  have hind : ∀ i, AEMeasurable ((C i).indicator f) μ := fun i => hf.indicator (hC i)
  calc ∑' i, ∫⁻ x in C i, f x ∂μ = ∑' i, ∫⁻ x, (C i).indicator f x ∂μ := by
        simp_rw [lintegral_indicator (hC _)]
    _ = ∫⁻ x, ∑' i, (C i).indicator f x ∂μ := (lintegral_tsum hind).symm
    _ ≤ ∫⁻ x, k * S.indicator f x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hk] with x hx
        by_cases hxS : x ∈ S
        · have hsum : ∑' i, (C i).indicator f x = ∑' _ : {i | x ∈ C i}, f x := by
            rw [tsum_subtype {i | x ∈ C i} (fun _ => f x)]
            refine tsum_congr fun i => ?_
            by_cases hi : x ∈ C i <;> simp [hi]
          rw [hsum, ENNReal.tsum_const, Set.indicator_of_mem hxS]
          gcongr
          calc (ENat.card {i | x ∈ C i} : ℝ≥0∞) = (({i | x ∈ C i}.encard : ℕ∞) : ℝ≥0∞) := rfl
            _ ≤ ((k : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hx
            _ = k := by simp
        · have w579418 : ∀ i, (C i).indicator f x = 0 := fun i =>
            Set.indicator_of_notMem (fun h => hxS (hCS i h)) f
          simp only [w579418, tsum_zero]
          exact zero_le
    _ = k * ∫⁻ x in S, f x ∂μ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator hS]

end w387988
