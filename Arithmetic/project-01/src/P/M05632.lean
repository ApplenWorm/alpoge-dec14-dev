import P.M98206
import P.M50399
import P.M71913

namespace w123946

open Matrix MvPolynomial w242173.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def w841992 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end w123946
