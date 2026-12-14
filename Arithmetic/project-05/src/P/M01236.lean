module
public import P.M34928
public import P.M59062
public import P.M35996
public import P.M90854

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

theorem w435978 : w605423 := by
  intro G hG _ H hH
  have hK : w767388 (w126701^[7] G) := hG.w812168 7
  have hM : Lift (w126701^[7] G) (w126701^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine w439130.V.v992012.w451509.w632517 _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (w140429 _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.w111181 (i := 2) (by norm_num) b).trans ?_
  have w376869 : w126701^[8] G b = w126701 (w126701^[7] G) b := by rw [Function.iterate_succ_apply']
  exact w376869 ▸ hH b

end w439130.v262029.w374723.w410618
