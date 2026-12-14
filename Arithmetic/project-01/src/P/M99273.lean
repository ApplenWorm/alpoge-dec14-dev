import P.M82975
import P.M35805
set_option autoImplicit false

namespace w341306
theorem w535328 : v354052 → w945519 := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (w478749.w502884 K g).1
  obtain ⟨b, hb⟩ := hc _ (w478749.M K g) _ ((w478749.Q K g).comp (w478749.M K g).subtype.toAddMonoidHom) rfl (w478749.w502884 K g).2.2
  exact w478749.fin K g c l b hb
end w341306
