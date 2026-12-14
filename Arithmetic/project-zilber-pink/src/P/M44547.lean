module

public import P.M18687
import P.M91195
import P.M51285
import P.M27266
import P.M67195
import P.M62211
import P.M55384

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961

theorem w569298 : w357961.w016441 :=
  let ⟨c⟩ := w357961.v810778.w423685.w549186
  w357961.v174784.v452872 c

theorem w211205 : ∃ A : v746865, w230002 A := by
  obtain ⟨m⟩ := w569298
  obtain ⟨m'⟩ := m.w879574.w347637
  obtain ⟨P⟩ := m'.w457598
  obtain ⟨Z⟩ := P.w912216
  exact Z.w793857

theorem w658702 : w356041 :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.w868376, h.w512593, h.w173977, h.w129448, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem w469181 (w727006 : ∀ (A : v746865) (d : v622112 A), d.w339979 2000) : w771794 :=
  ⟨w211205, w357961.w378748, w727006, w658702⟩

theorem w505422 : w771794 := w469181 w883580.v602443.w256290

end w883580
