import P.M19671
import P.M99117
set_option autoImplicit false

namespace w258468.w550122
theorem sym : w258468.w190434 := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := v044035 hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end w258468.w550122
