import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w093825 : w412501 := by
  intro A hA G' hG'
  have w727006 : v074912.v602443 A := (hA.2.2.1 A fun _ => le_rfl).1.1
  refine w439130.v262029.w374723.w374404.w214765.minpoly A G' ⟨hA.1, fun b => ?_⟩ w727006
  have h := hA.1.w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG' b)

end w439130.v262029.w374723.w410618
