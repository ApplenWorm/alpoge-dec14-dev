module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace w883580.Field.w264774

theorem w261611 {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (w209012 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ w421579 ∈ C, f w421579 ≤ B + 1 ∧ s * dist w421579 S₀ ≤ B + 1 ∧ ∀ u ∈ C, f w421579 - 1 - s * dist u w421579 ≤ f u := by
  have w713276 : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, w209012, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨w421579, w935674, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt w713276 (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ w209012
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist w421579 S₀ := mul_nonneg hs.le dist_nonneg
  have w296595 := hf w421579 w935674
  refine ⟨w421579, w935674, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have w881442 : dist u S₀ ≤ dist u w421579 + dist w421579 S₀ := dist_triangle u w421579 S₀
  have := mul_le_mul_of_nonneg_left w881442 hs.le
  linarith

end w883580.Field.w264774
