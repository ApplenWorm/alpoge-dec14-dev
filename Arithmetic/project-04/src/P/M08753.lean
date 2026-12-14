import P.M69038
import P.M84149

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField

theorem v878926 : w803620.w322361 := by
  classical
  intro w676138 sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : w976848 fun k K _ _ _ => GT.w909576 k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine w077243 h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine w204339 h F fun Ω R _ _ _ _ _ _ w281695 a b => ?_
  obtain ⟨w442252, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨w971688, n', y, D, -, -, w995763, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D w442252 tb
    ⟨w971688, w995763, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ w281695 b a

end w803620.w695254
