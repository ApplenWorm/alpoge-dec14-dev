module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w886946
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem w999561 [Algebra w687479 ℂ] {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : w012146 v T) (a : F →ₐ[w687479] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation w687479 ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have w239453 : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower w687479 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation w687479 F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, w239453]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, w215061⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential w215061
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, w239453] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end w439130.w611278.v274497.w886946
