import Mathlib
import P.M33870
import P.M56506
import P.M26144
import P.M32351
import P.M12218

namespace v648205

theorem w141451 : w784830 := by
  intro K _ _ c ξ hξ w420915
  obtain ⟨w545084, w315680, w949776, -, -, ⟨C, hC⟩, -⟩ := w838313.w416776 c
  have h : ξ = w545084 := w838313.w201745 hξ w315680 fun s hs ↦ by rw [w420915 s hs, w949776 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end v648205
