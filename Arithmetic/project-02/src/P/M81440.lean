module
public import P.M30960

@[expose] public section

noncomputable section
namespace w387988.w607049
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {w528699 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w316707 : Type} {ρ : w316707 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem w639855 (w972207 : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (w972207 o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207) :
    ψ ⟨w (w972207 o), w907635 (w972207 o)⟩ = 1 := by
  rw [show (⟨w (w972207 o), w907635 (w972207 o)⟩ : w787058 x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem w528830 (w972207 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207)
    (hψ : ∀ f, (ψ f : w975090 F d) = algebraMap _ (w975090 F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (w975090 F d) (Φ (w (w972207 l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (w753350 Φ w w972207)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem w763141 (w972207 : Fin (r + 1) → ι)
    (w013895 : ∀ i, aeval (fun l => w (w972207 l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : w787058 x w →ₐ[F] w753350 Φ w w972207) (i : w316707) :
    aeval (fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → w787058 x w := fun l => ⟨w (w972207 l), w907635 (w972207 l)⟩
  have w107972 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have w573381 := MvPolynomial.comp_aeval_apply (R := k) p
      ((w787058 x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at w573381
    rw [w573381]
    exact w013895 i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (w753350 Φ w w972207) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (w753350 Φ w w972207),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (w753350 Φ w w972207),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have w148321 := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [w107972, map_zero] at w148321
  exact w148321.symm

end w387988.w607049
