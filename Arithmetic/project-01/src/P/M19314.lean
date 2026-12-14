import P.M50399
import P.M93374
import P.M06476

namespace w239205

open w217432 Height w123946 w242173.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def w140551 {k : Type} [Field k] (E : ℚ → k) (θ : w811617 n → k) (g : k → k) (N : ℕ)
    (U : w811617 n →ₗ[ℚ] w811617 n) : Prop :=
  (∀ l ∈ w829584 n, U l ∈ w829584 n) ∧ ∀ a, N • a ∈ w829584 n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ w829584 n → g (E (w419095 a b)) = E (w419095 (U a) (U b))

end

end w239205
