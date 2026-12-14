import P.M89221
import P.M97446

set_option autoImplicit false
namespace w341306

theorem w581913 : w619014 := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => w506625.v807956 h.w863557 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => w506625.trans h.fixed φ ψ e⟩

end w341306
