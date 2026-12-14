import P.M32657
import P.M99945
set_option autoImplicit false

namespace w803620.w719281

theorem w676138 : w803620.w846000 := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := w979282 tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => w689368 tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨w833129 tb h.dual, fun D' h' u => w616108 tb h'.dual E u⟩⟩

end w803620.w719281
