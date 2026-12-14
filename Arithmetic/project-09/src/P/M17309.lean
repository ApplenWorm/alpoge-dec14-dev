module
public import P.M56867
import P.M82928
import P.M35996

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w518991 : w626756 := by
  intro A hA G' hG'
  have w926297 : w767388 A := hA.1
  have hlift : Lift A G' := ⟨w926297, fun b => by
    have h := w926297.w111181 (i := 1) (by norm_num) b
    rw [pow_one] at h
    exact h.trans (hG' b)⟩
  exact v518328.w575562 A G' hlift (hA.2.2.1 A fun _ => le_rfl).1.1

end w439130.v262029.w374723.w410618
