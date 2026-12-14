import P.M83051

namespace w439130.w902588

open scoped Classical

open IntermediateField

private theorem v060362 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def w851075 {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem w752832 : w845505 := by
  intro w415848 hAlg w351038 k F _ _ _ hC x hx
  obtain ⟨w592256, hfin⟩ := w415848 k F x hx
  have := hC.w734117
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have w046262 : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp w592256
  obtain ⟨A₀, w571062, w115160⟩ := w351038 k (adjoin k {x}) (AdjoinSimple.gen k x) w046262
    (v060362 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have w093010 : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [w571062, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨w851075 A w093010, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [w115160, map_one] at h
  exact h

end w439130.w902588
