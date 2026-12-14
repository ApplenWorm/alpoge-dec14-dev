import P.M82975
import P.M93441
set_option autoImplicit false

namespace w341306

theorem w433318 : w198344 := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, w277002, w747348, hb⟩ := w805095.v569708 (w805095.w410811 K) S g hg
  rw [h] at w747348
  exact ⟨γ, b, w277002, w747348.trans (w805095.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end w341306
