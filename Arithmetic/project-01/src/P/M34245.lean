import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M27385
import P.M99660
import P.M36174
import P.M85179
import P.M21111
import P.M77679
set_option autoImplicit false

namespace w810138

theorem w070936 : w438664 := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨w751773.w497974 h hs, w751773.w124979 h s⟩,
    fun Y hY hS => w751773.w967566 h hY hS, fun s hs => ⟨w575238.w084832 h hs,
      w123293.w500760 h hs⟩, fun 𝔩 w235144 => w518232.w917354 𝔩 w235144 ?_⟩
  intro Y hY hS
  exact (w751773.w967566 h hY hS).exists

end w810138
