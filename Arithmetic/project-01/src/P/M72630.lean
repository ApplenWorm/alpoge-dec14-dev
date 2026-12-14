module

public import P.M03648

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257

open w439130.V.w618655 w439130.w364882

public theorem w297632 : w299583 := by
  intro K _ _ ι μ w v _ w573381 w005232
  have w748681 : w978860 v ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (w573381 k).1)
  have hAC : w978860 v ≤ (integralClosure (w978860 w) K).restrictScalars ℚ :=
    Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact (w573381 k).2)
  let toC : w978860 v →+* integralClosure (w978860 w) K :=
    { toFun := fun a => ⟨a, hAC a.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra (w978860 v) (gen w) := (Subalgebra.inclusion w748681).toAlgebra
  haveI : FaithfulSMul (w978860 v) (gen w) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective w748681)
  haveI : IsIntegrallyClosedIn (w978860 v) (gen w) := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subalgebra.inclusion_injective w748681, fun {x} hx => ?_⟩
    have hxC : IsIntegral (integralClosure (w978860 w) K) (x : K) :=
      IsIntegral.map_of_comp_eq toC (algebraMap (gen w) K) (RingHom.ext fun _ => rfl) hx
    have hxB : IsIntegral (w978860 w) (x : K) :=
      isIntegral_trans (A := integralClosure (w978860 w) K) _ hxC
    exact ⟨⟨x, w005232 x x.2 hxB⟩, Subtype.ext rfl⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (w978860 v) (gen w)

end w439130.w611278.w960669.w795571.v612257
