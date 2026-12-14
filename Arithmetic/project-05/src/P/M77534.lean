module
public import P.M34928
public import P.M81183
public import P.M35996

public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

theorem w616173 : w924461 := by
  intro G hG _ G' hG'
  refine w798481.w044061 (w126701^[7] G) G' ⟨hG.w812168 7, fun b => ?_⟩
  have h := (hG.w812168 7).w111181 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' w126701 7 G] at h
  exact h.trans (hG' b)

end w439130.v262029.w374723.w410618
