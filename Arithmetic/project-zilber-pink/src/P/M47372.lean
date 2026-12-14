module
public import P.M94128

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w435568 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, w485894 p γ → v010796 B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, w485894 p (d v)) (hc : ∀ v, w485894 p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, w485894 p (d' v)) ∧ (∀ v, w485894 p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      w225675 (v812354 p N (fun v => (v957874 B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, w441391 N d' c' μ ∂B.m + w225675 (v812354 p N y s) ^ 2 := by
  classical
  choose w592082 nd w958848 hd' using fun v => w715958 (hd v) hδ
  choose w425977 w597550 w827205 hc' using fun v => w715958 (hc v) hδ
  let π : ℝ → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) := fun μ => (fun v => w592082 v μ, fun v => w425977 v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v => w958848 v).prodMk (Measurable.of_eval fun v => w827205 v)
  let γ : (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ → ℝ≥0 := fun i =>
    (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, w485894 p (γ i) := fun i => w485894.v011996.v371112 (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := by
    intro i j hij μ
    by_cases hμ : π μ = i
    · have hj : π μ ≠ j := hμ ▸ hij
      simp [γ, Set.indicator, hj]
    · simp [γ, Set.indicator, hμ]
  let S := (Fintype.piFinset fun v => Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v => Finset.range (w597550 v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.2 v : ℝ≥0) * δ
  have w107972 : ∀ (w : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0) v μ, π μ ∈ S →
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    intro w v μ hS
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ)]
    · simp [γ, Set.indicator]
    · intro i _ hi
      simp [γ, Set.indicator, Ne.symm hi]
    · exact fun h => absurd hS h
  refine ⟨fun v => ∑ i ∈ S, a v i • γ i, fun v => ∑ i ∈ S, b v i • γ i, fun v => w093637 γ hγ (a v) S,
    fun v => w093637 γ hγ (b v) S, ?_, w457564 B N s hy γ (fun i => π ⁻¹' {i}) (fun i => rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by
    simp only [S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun v => (hd' v μ hμ).1, fun v => (hc' v μ hμ).1⟩
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (by linarith [hμ.1])
  beta_reduce
  rw [w107972 a v μ hS, w107972 b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨by rw [abs_sub_comm]; exact (hd' v μ hμ).2, by rw [abs_sub_comm]; exact (hc' v μ hμ).2⟩

end w883580.Cone.w551565
