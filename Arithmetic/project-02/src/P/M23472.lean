module
public import P.M34928
import P.M21469

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

theorem w001685 : w268237 := by
  intro G hG _ G' hG'
  refine w310451 G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ w126701 G b := hG.w111181 (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.w375972 1 7 b).trans (hG' b))

end w439130.v262029.w374723.w410618
