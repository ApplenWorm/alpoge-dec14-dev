import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w838493 : w846283 := by
  intro A hA G hG
  obtain ⟨hA₀, -, hloc, -⟩ := hA
  have hI := (hloc A fun _ => le_rfl).1
  refine w439130.v262029.w374723.w374404.w214765.transfer A G ⟨hA₀, fun b => ?_⟩ hI.1 hI.2.2.2.2.2.2.1
  have h := hA₀.w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG b)

end w439130.v262029.w374723.w410618
