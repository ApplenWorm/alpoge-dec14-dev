import Mathlib
import P.M33870
import P.M23285

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K : Type*} [Field K] [NumberField K]

theorem w353716 {S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s := by
  have hf := v648205.w507089.v043024.w366413 K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator S) (hf.indicator T)
  exact Set.indicator_le_indicator_of_subset h h0 v

theorem w201455 (S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  have hf := v648205.w507089.v043024.w366413 K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype (S ∪ T) (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    ← Summable.tsum_add (hf.indicator S) (hf.indicator T)]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator (S ∪ T))
    ((hf.indicator S).add (hf.indicator T))
  have w573381 := h0 v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [Set.indicator_apply, hS, hT, w573381]

end v043024

end w507089

end v648205
