import P.M83051

namespace w439130.w902588

open scoped Classical

theorem w441465 : w324533 := by
  intro hX k F _ _ _ hF L hL
  obtain ⟨x, hxL, w181111⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hL)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hc =>
    w181111 (IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
  obtain ⟨w592256, hfin⟩ := hX k F x hxc
  set x' : L := ⟨x, hxL⟩
  set M : IntermediateField k L := IntermediateField.adjoin k {x'}
  let _ : Algebra M F := ((algebraMap L F).comp (algebraMap M L)).toAlgebra
  have _ : IsScalarTower M L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w428092 : M.map L.val = IntermediateField.adjoin k {x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : IntermediateField.adjoin k {x} ≃+* M :=
    ((M.equivMap L.val).trans (IntermediateField.equivOfEq w428092)).symm.toRingEquiv
  have _ : FiniteDimensional M F :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl F) (by
      ext y
      obtain ⟨w, rfl⟩ := e.symm.surjective y
      have key : ((e.symm w : IntermediateField.adjoin k {x}) : F) = ((w : L) : F) := rfl
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply,
        RingEquiv.refl_apply]
      exact key.symm)
  have _ : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite M L F
  refine ⟨⟨hF.w026728, hF.w734117, x', ?_, FiniteDimensional.left M L F⟩, inferInstance⟩
  exact (transcendental_algebraMap_iff (A := F) (algebraMap L F).injective).mp w592256

end w439130.w902588
