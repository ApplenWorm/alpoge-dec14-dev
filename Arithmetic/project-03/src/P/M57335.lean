import P.M98976
import P.M50399
import P.M06476
import P.M82723

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev w696799 (L : w870640) (n : Type) := v419327 L →* AddMonoid.End (w811617 n ⧸ w829584 n)

def v405338 {L : w870640} (E : ℚ → w340002) (θ : w811617 n → w340002) (Φ : w696799 L n) : Prop :=
  ∀ τ (a a' : w811617 n), Φ τ a = a' → ∃ c : w340002, c ≠ 0 ∧ (fun b => τ.1 (w972854 4 E θ a b)) = c • w972854 4 E θ a'

end w357067.K

end
