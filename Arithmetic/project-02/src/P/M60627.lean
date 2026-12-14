module
public import P.M30960
public import P.M65196

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F}
  {r d : ℕ}

theorem w820427 [CharZero F] (w972207 : Fin (r + 1) → ι)
    (w441057 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w120671 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (w355875 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, w441057 j t * MvPowerSeries.pderiv t f))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (hψ : ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f))
    (g : w787058 x w)
    (hg : ∀ j, ∑ t, w441057 j t * MvPowerSeries.pderiv t (g : MvPowerSeries T F) = 0) :
    ψ g = algebraMap (AlgebraicClosure F) (w753350 Φ w w972207)
      (algebraMap F (AlgebraicClosure F)
        (MvPowerSeries.constantCoeff (g : MvPowerSeries T F))) := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have hD : ∀ j, MvPowerSeries.pderiv j (Φ (g : MvPowerSeries T F)) = 0 := fun j => by
    rw [w355875, hg j, map_zero]
  have hc := w559362 (Φ (g : MvPowerSeries T F)) hD
  rw [w120671] at hc
  apply Subtype.ext
  rw [hψ, hc, ← IsScalarTower.algebraMap_apply]
  rfl

end w387988.w607049
