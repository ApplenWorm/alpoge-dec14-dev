module
public import P.M57173

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private theorem w576990 (w703352 : w293809) {K L : Type} [Field K]
    [NumberField K] [Field L] [Algebra K L] [FiniteDimensional K L] (W : WeierstrassCurve K)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (ρ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (hρ : ∀ (σ : L ≃ₐ[K] L) v,
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
        e ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (w264725 : ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ ρ.range) : w763110 W p := by
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let f : (Fin 2 → ZMod p) →+ w316265 W :=
    (WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e
  have hf : Function.Injective f :=
    (WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he
  obtain ⟨e', w681963, -⟩ := w703352 K W p hΔ hp
  have w796801 : ∀ v, p • f v = 0 := fun v => by
    rw [← map_nsmul, show p • v = 0 from by ext i; simp, map_zero]
  choose g hg using fun v => (AddMonoidHom.mem_range).1 (w681963.2 (f v) (w796801 v))
  have hginj : Function.Injective g := fun v w hvw => hf (by rw [← hg v, ← hg w, hvw])
  refine ⟨f, ⟨hf, fun T hT => ?_⟩, fun s => ?_⟩
  · obtain ⟨w, rfl⟩ := (AddMonoidHom.mem_range).1 (w681963.2 T hT)
    obtain ⟨v, rfl⟩ := (Finite.injective_iff_surjective.1 hginj) w
    exact ⟨v, (hg v).symm⟩
  · obtain ⟨σ, hσ⟩ := w264725 s
    refine ⟨σ.liftNormal (AlgebraicClosure K), fun v => ?_⟩
    have hcomp :
        ((σ.liftNormal (AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp
          ι) = ι.comp (σ : L →ₐ[K] L) :=
      AlgHom.ext fun x => σ.liftNormal_commutes (AlgebraicClosure K) x
    have h1 := hρ σ v
    rw [hσ] at h1
    simp only [w465311, f, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hcomp]
    rw [← WeierstrassCurve.Affine.Point.map_map, h1]
    rfl

open Classical in
theorem w881614 (w703352 : w293809) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range)
    (ρ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (hρ : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
      e ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (w619423 : ¬ w763110 W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ ρ.range := by
  exact fun w264725 => w619423 (w576990 w703352 W hΔ p hp e he.1 ρ hρ w264725)

end w387988
