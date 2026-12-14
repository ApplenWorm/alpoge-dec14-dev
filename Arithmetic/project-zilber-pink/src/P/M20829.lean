module

public import P.M44547
public import P.M22030
import P.M65951

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961

theorem w579531 : ∃ A : v746865, w230002 A ∧ Field.w347031 A := by
  obtain ⟨m⟩ := w569298
  obtain ⟨m'⟩ := m.w879574.w347637
  obtain ⟨P⟩ := m'.w457598
  obtain ⟨Z⟩ := P.w912216
  obtain ⟨A, h1, h2⟩ := Z.w797954
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end w883580
