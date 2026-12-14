import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280

theorem w106320 : w525680 := by
  intro _ L Ω _ _ ψ
  refine ⟨Flat.epi_of_flat_of_surjective _, fun X _ q h => ?_⟩
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => ψ.injective (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let φ := (Scheme.stalkClosedPointTo q).hom.codRestrict ψ.range fun a => h ⟨_, a, rfl, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp φ)) ≫ X.fromSpecStalk _, ?_⟩
  refine .trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk q)
  rw [← Spec.map_comp_assoc]
  congr 2
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (φ a))

end w439130.w285463.v296206
