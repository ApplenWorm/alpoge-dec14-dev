module

public import P.M82324

@[expose] public section

namespace w387988

open WeierstrassCurve

theorem w282108 : w635278 := by
  classical
  rintro w428092 ⟨C, hC⟩
  refine ⟨C, fun F _ _ W p T ρ hΔ hp hp3 hT hρ σ => ?_⟩
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have w870431 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have w502249 : w546650 (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [w428092 F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (w420111 W) := by
    rw [baseChange, map_c₄, map_Δ, w420111, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ w870431 hp hp3 hT'
  rwa [hj, w502249] at this

end w387988
