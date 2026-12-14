import P.M19671
import P.M88208
set_option autoImplicit false
namespace w258468.w949994

theorem w879383 : w258468.w412568 := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := w915236 fg h F (w258468.v558972 k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end w258468.w949994
