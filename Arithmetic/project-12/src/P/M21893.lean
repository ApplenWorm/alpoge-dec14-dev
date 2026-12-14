module

public import P.M61814
import P.M91622
import P.M50888

@[expose] public section

namespace w357961.v810778
variable [Val] {D i x x' w s : ℕ} {p : w049791}
theorem w023154 (h : w483981 D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    v905648 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (w617791.w578133 h).elim fun S => w617791.w918998 S hx hs
theorem w232564 (h : w483981 D i p x w s) (hs : w ≤ s) : w456176 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (w617791.w578133 h).elim fun S => w617791.w958269 S hs

end w357961.v810778
