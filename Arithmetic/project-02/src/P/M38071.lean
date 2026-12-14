import P.M02339
import P.M51105

namespace w439130.w705092

def w815443 : ℕ → ℕ := V.w618655.w126701^[24] fun b => ack (4 * b + 21) (b + 5)

def w086644 : Prop :=
  Computable w815443 ∧ ∀ g d : ℕ, d ≤ g → w673823 d g (1 / (g + 1)) (w815443 g)

end w439130.w705092
