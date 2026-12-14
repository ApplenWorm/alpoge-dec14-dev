import Mathlib
import P.M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w212489 {g : ℕ} (w513829 : w906474 ℝ (w990159 (g := g)) (w624951 g)) (α : ℂ → w541248 g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ w624951 g) (φ : v460876 g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (w990159 (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have w023342 : ∀ i j, AnalyticAt ℝ (fun z => w990159 (α z) i j) u := fun i j =>
    (w513829 i j (α u) hu).comp hα'
  have w354342 : (fun z => φ (w990159 (α z))) =
      fun z => ∑ i, ∑ j, w990159 (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (w990159 (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [w354342]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (w023342 i j).mul analyticAt_const

theorem w916747 : w502543 := by
  intro w630743 w030712 w433867 g α Δ L hΔ hα hmaps w780697 hu2 hN hL w000881
  have w513829 : w906474 ℝ (w990159 (g := g)) (w624951 g) := (w030712 g).2.1
  have hdiff : ∀ u ∈ Δ, w990159 (α u) - w990159 (α w780697) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have w330347 : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (w990159 (α z)) - φ (w990159 (α w780697))) Δ := fun z hz =>
      (w212489 w513829 α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have w579418 : (fun z => φ (w990159 (α z)) - φ (w990159 (α w780697))) =ᶠ[𝓝 w780697] 0 := by
      filter_upwards [w000881] with z hz
      simp [← map_sub, w330347 _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 w579418 hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, v645707 (w990159 (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : w990159 (α u) * a - a * w990159 (α u) =
        (w990159 (α w780697) * a - a * w990159 (α w780697)) +
          ((w990159 (α u) - w990159 (α w780697)) * a - a * (w990159 (α u) - w990159 (α w780697))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, w990159 (α u) * w990159 (α u) = -1 := fun u hu =>
    ((w630743 g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => w990159 (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (w513829 i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    w433867 g ℂ Δ (fun u => w990159 (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu w780697 hu2⟩

end w810138.w468798
