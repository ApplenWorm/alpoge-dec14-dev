import P.M06270
import P.M56317
import P.M53107
import P.M98171
import P.M92045
import P.M61144

namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
theorem w858573 : w705310 := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : w403962.w926509.w909624 (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    w403962.w926509.w788935 (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem w116947 : w891440 := w847371 w858573 w781575
    w918578 w238976 w875586

end w403962.w560503

