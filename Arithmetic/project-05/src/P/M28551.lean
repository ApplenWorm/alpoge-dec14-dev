import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w899288 : w184491 := by
  intro A hA G' hG'
  have hq : w332159 A := (hA.2.2.1 A fun _ => le_rfl).1.2.2.1
  refine w439130.v262029.w374723.w374404.w214765.kernel A G' ⟨hA.1, fun b => ?_⟩ hq
  have h := hA.1.w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end w439130.v262029.w374723.w410618
