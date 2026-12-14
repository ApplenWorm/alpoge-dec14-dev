import P.M94968
import P.M32394
set_option autoImplicit false

open Filter Topology w341306 w341306.w776185
open Matrix hiding vec
open scoped InnerProductSpace

namespace w675311.w776185
theorem w772473 : w804453 → w285585 → w068017 := by
  intro gp w398810 B _ _ _ n r O θ 𝓗 h p Φ t₀ x w464246 m hx pos
  obtain ⟨C, A, Y, C0, -, w590009, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, w358304, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := w464246.differentiableAt.isBigO_sub.exists_nonneg
  have w770535 : ∀ β : Fin r → ℂ, w142498 β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine w398810 p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (w171972.w513605 w464246 (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (w171972.w857745 _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) w590009).trans (one_mulVec _))
  · filter_upwards [w464246.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      w171972.v952775 g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := w358304.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [w171972.w825663 (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), w770535, w770535, w770535, w770535, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end w675311.w776185
