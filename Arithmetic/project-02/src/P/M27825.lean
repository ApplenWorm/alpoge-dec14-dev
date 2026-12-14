import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 w439130.v262029.w374723.w374404

theorem w600346 : w961356 := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (w126701^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.w812168 3).w111181 (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact w233444.pole w214765.mono w519636.ext w519636.w683356 w214765.level _ _ _ _ (w149455 h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (w218304 w233444 h loc)

end w439130.v262029.w374723.w410618
