import P.M66801
import P.M29007

namespace w439130.v274497
open NumberField

theorem w180504 (h : w104713) : w351061.w247849 :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, w351061.w719260] using this

end w439130.v274497
