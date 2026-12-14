import P.M97261
import P.M04784
import P.M19314

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def w900565 (Ω : Matrix n n ℂ) (φ : w811617 n → w811617 n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, w443008 Ω (v382633 (φ a)) = N *ᵥ w443008 Ω (v382633 a)

end w892023
