module

public import P.M50270

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem w436858 (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, w834210 y a o⟩ : w667821 B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (w667821 B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem w670052 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    w270602 B T hy o o = 1 := by
  have h : w475831 B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [w270602, h]

private theorem w413051 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y o)).range =
      w709580 T (w270602 B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (w436858 y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, w709580, w670052, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem w250138 : w146929 := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : w667821 B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (w667821 B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (w413051 T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end w439130.w611278.w141474
