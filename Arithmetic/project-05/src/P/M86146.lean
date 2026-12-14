module
public import P.M58571
public import P.M05909

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w648448 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def w776381 : Prop := w924698 → w648448

end w439130.w409989
