import P.M35447
import P.M80764
import P.M63968

namespace w439130.w902588.w647378

theorem w471884 : w613088 := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun w601432 hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion w601432).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := w121324.w641943 K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := w121324.w229125 x hx
    rw [← hc]
    exact c.2

end w439130.w902588.w647378
