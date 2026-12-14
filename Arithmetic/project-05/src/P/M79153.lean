module
public import P.M34928
public import P.M19627
public import P.M80821

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

theorem w409572 (size : w713627) : w444116 := by
  intro G hG hC G' hG'
  have h3 : w767388 (w126701^[3] G) := hG.w812168 3
  have h4 : w767388 (w126701^[4] G) := hG.w812168 4
  have w579418 : w798481.w682428 (w126701^[4] G) := by
    refine w798481.w174525 _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.w111181 (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' w126701] at this
    exact this
  refine w798481.w189232 _ _ ⟨h4, fun b => ?_⟩ w579418
  have := h4.w111181 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' w126701] at this
  exact this.trans ((hG.w375972 5 3 b).trans (hG' b))

end w439130.v262029.w374723.w410618
