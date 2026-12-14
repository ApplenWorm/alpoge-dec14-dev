module

public import P.M26652
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace w243448

theorem w898086 :
    Tendsto (fun τ : ℍ ↦ ‖w695924 τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have w303042 : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (w303042.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [w695924, div_eq_mul_inv]

theorem w687581 : (Set.range w695924).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (w898086.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem w358098 {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (w695924 τ) = Q.eval (w695924 τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (w687581.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end w243448
