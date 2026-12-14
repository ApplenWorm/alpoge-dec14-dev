module
public import P.M58571
public import P.M29757

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w320984 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def w116548 : Prop := {n : ℕ | w223414 3 n ∧ w223414 3 (n + 2)}.Finite

def w752572 : Prop := ∀ n : ℕ, w958142 n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def w323356 : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def w168232 : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def w850066 : Prop := w323356 → w168232

def w771197 : Prop :=
  ∀ ε K : ℝ, 0 < ε → w481361 ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def w257073 : Prop :=
  w752572 → w168232 → w771197 → w705132 → w320984

def w260025 : Prop := (∃ K, w052222 (1 / 10) K) → w116548

end w439130.w409989
