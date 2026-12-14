module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

theorem w276598 : w444143 := by
  classical
  intro w419093 w073994 L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact w073994 L W p _ (w546650 W p T) hΔ hp hp3 hT' (w419093 L L _ W f p T).symm

end w387988
