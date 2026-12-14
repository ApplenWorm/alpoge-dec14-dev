import P.M00897
import P.M63374
set_option autoImplicit false
namespace w258468.w402967.V
theorem v952861 (w589699 : w258468.w736967) : w258468.V.w359334 := ⟨_, fun _ => w236842 rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, w425015, h⟩ hu ⟨_, w155750, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, w586492, a, b⟩, e⟩ := w706956 w589699 n hz hs top w425015 (w204939.1 h).1 ((w204939.1 h).2 0) hu w155750 (w204939.1 h').1 (w204939.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, w586492, w204939.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end w258468.w402967.V
