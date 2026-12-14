module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma w138964 {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
    (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[K] L) : L →ₐ[K] L) P = P := by
  cases P <;> rfl

open Classical in
private lemma w022157 {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
    (σ τ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((σ * τ : L ≃ₐ[K] L) : L →ₐ[K] L) P =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L)
        (WeierstrassCurve.Affine.Point.map (W' := W) (τ : L →ₐ[K] L) P) := by
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

open Classical in
theorem w767045 {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    ∃ ρ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p), ∀ (σ : L ≃ₐ[K] L) v,
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
        e ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  have hmem : ∀ (σ : L ≃ₐ[K] L) (v : Fin 2 → ZMod p), ∃ w,
      e w = WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) := by
    intro σ v
    refine AddMonoidHom.mem_range.mp (he.2 _ ?_)
    have w573381 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, w573381, map_zero, map_zero]
  choose g hg using hmem
  have hg1 : ∀ v, g 1 v = v := fun v => he.1 (by rw [hg, w138964])
  have w379756 : ∀ σ τ v, g (σ * τ) v = g σ (g τ v) := fun σ τ v =>
    he.1 (by rw [hg, hg, hg, w022157])
  let G : (L ≃ₐ[K] L) → (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := fun σ =>
    { toFun := g σ
      map_zero' := he.1 (by rw [hg, map_zero, map_zero])
      map_add' := fun v w => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
  let M : (L ≃ₐ[K] L) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun := fun σ => LinearMap.toMatrix' ((G σ).toZModLinearMap p)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext hg1)
      map_mul' := fun σ τ => by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (w379756 σ τ)) }
  refine ⟨M.toHomUnits, fun σ v => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  change _ = e (LinearMap.toMatrix' ((G σ).toZModLinearMap p) *ᵥ v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg σ v).symm

end w387988
