import P.M50399
import P.M06476
import P.M82723

namespace w892023

open w217432 w123946 w242173.K Matrix
open v790910 NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def w270328 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : w811617 n → w811617 n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, w443008 Ω' (v382633 (φ a)) = N *ᵥ w443008 Ω (v382633 a)

end

end w892023
