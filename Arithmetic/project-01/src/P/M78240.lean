module
public import P.M51584

@[expose] public section

namespace w702762
open NumberField Module

def w784930 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  w468562 {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

end w702762
