module

public import P.M82324

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem w150913 (T : w316265 W) : w465311 W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem w659062 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : w316265 W) : w465311 W (σ * τ) T = w465311 W σ (w465311 W τ T) := by
  cases T <;> rfl

open Classical in
private theorem w518739 {p : ℕ} {e : (Fin 2 → ZMod p) →+ w316265 W}
    (he : w900482 W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : w465311 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have w573381 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, w573381, map_zero, map_zero]

theorem w859689 : w512045 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using w518739 he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, w659062, ← ha τ, ← ha σ])
  have w313712 (v) : a 1 v = v := he.1 (by rw [ha, w150913])
  have w081924 (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (w081924 σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext w313712)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end w387988
