module
public import P.M01398
public import P.M33117

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
theorem w458393 (w039027 : w848058) (w703352 : w293809) {K L : Type}
    [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    (W : WeierstrassCurve K) (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (σ : L ≃ₐ[K] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
      e (M.mulVec v)) : σ ζ = ζ ^ M.det.val := by
  obtain ⟨he, -⟩ := he
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let Φ := WeierstrassCurve.Affine.Point.map (W' := W) ι
  have hΦ : Function.Injective Φ := WeierstrassCurve.Affine.Point.map_injective _
  let e' : (Fin 2 → ZMod p) →+ w316265 W := Φ.comp e
  have w710571 (v : Fin 2 → ZMod p) : p • v = 0 := by
    ext i
    simp [nsmul_eq_mul]
  obtain ⟨e₀, ⟨he₀, hr₀⟩, -⟩ := w703352 K W p hW hp
  let g : (Fin 2 → ZMod p) ≃ {T : w316265 W // p • T = 0} :=
    Equiv.ofBijective (fun v => ⟨e₀ v, by rw [← map_nsmul, w710571, map_zero]⟩)
      ⟨fun v w h => he₀ (congrArg Subtype.val h), fun T => by
        obtain ⟨v, w573381⟩ := hr₀ T.1 T.2
        exact ⟨v, Subtype.ext w573381⟩⟩
  let f : (Fin 2 → ZMod p) → {T : w316265 W // p • T = 0} :=
    fun v => ⟨e' v, by rw [← map_nsmul, w710571, map_zero]⟩
  have hf : Function.Injective f := fun v w h => he (hΦ (congrArg Subtype.val h))
  have hgf : Function.Surjective (g.symm ∘ f) :=
    Finite.injective_iff_surjective.1 (g.symm.injective.comp hf)
  have w681963 : w900482 W p e' := by
    refine ⟨fun v w h => he (hΦ h), fun T hT => ?_⟩
    obtain ⟨v, w573381⟩ := hgf (g.symm ⟨T, hT⟩)
    exact ⟨v, congrArg Subtype.val (g.symm.injective w573381)⟩
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ.liftNormal (AlgebraicClosure K)
  have hτ (x : L) : τ (ι x) = ι (σ x) := σ.liftNormal_commutes (AlgebraicClosure K) x
  have hcomp : (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp ι =
      ι.comp (σ : L →ₐ[K] L) := AlgHom.ext hτ
  have hact (v : Fin 2 → ZMod p) : w465311 W τ (e' v) = e' (M.mulVec v) := by
    change WeierstrassCurve.Affine.Point.map (W' := W)
      (τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (Φ (e v)) = Φ (e (M.mulVec v))
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp, ← WeierstrassCurve.Affine.Point.map_map, hM]
  have key := w039027 K W p hW e' w681963 (ι ζ) (hζ.map_of_injective ι.injective) τ M hact
  exact ι.injective ((hτ ζ).symm.trans (key.trans (map_pow ι ζ _).symm))

end w387988
