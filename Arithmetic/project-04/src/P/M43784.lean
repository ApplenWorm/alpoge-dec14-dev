import P.M34828
import P.M52424

set_option autoImplicit false
namespace w056723.w583571

theorem w245612 : w056723.w437932.w993087 := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := w267064 (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end w056723.w583571
