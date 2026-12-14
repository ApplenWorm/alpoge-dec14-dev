import P.M22210
import P.M51105

namespace w439130.w705092

def w906611 (n : ℕ) : ℕ → ℕ := V.w618655.w126701^[n] fun b => ack (4 * b + 21) (b + 5)

def w589158 : Prop := Computable (w906611 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → w803467 g s (1 / (s + 1)) (w906611 22 s)

def w421021 : Prop := Computable (w906611 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → w348940 δ s (1 / (s + 1)) (w906611 23 s)

end w439130.w705092
