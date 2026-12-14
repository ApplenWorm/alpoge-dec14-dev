module
public import P.M58571

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w931301 : Prop :=
  ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card →
    ∏ a ∈ s, a = Nat.factorial n → ∃ a ∈ s, ∃ b ∈ s, a + m < b

def w868577 : Prop := w065701 → w931301

end w439130.w409989
