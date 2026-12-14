module
public import P.M58571
public import P.M95130
public import P.M29757

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w019900 : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ w345509 ((Nat.factorial n : ℤ) + b).natAbs

def w813774 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ w345509 ((a : ℤ) ^ n + b).natAbs

def w145154 : Prop := ∀ m : ℕ, w856042 m ≤ 4 ^ w345509 m

def w461056 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def w625846 : Prop :=
  w145154 → w461056 → (∃ K, w376569 1 K) →
    w019900

def w156379 : Prop := w145154 → w323492 → w813774

end w439130.w409989
