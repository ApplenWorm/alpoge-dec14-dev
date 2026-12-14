module
public import P.M58571
public import P.M29757

@[expose] public section

namespace w439130.w409989

open w351061 w387988

def w825055 (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def w870004 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (w467014 p)}.ncard : ℝ)

def w644638 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def w896519 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def w395050 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (w467014 p)

def w720967 : Prop := w644638 → w896519 → w395050

def w715768 : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def w252121 : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def w185888 : Prop := w715768 → w252121

def w804150 : Prop :=
  w395050 → w252121 →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → w825055 p n → ¬ p ^ 2 ∣ Nat.fib (w467014 p)

def w184319 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / w804813 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def w175902 : Prop :=
  w418395 → (∀ ε : ℝ, 0 < ε → ∃ K, w432191 ε K) → w184319

def w824480 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ w825055 p n) →
    w804813 (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def w030325 : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def w229696 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def w877182 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n}.ncard : ℝ)

def w784572 : Prop :=
  w184319 → w824480 → w030325 → w229696 →
    w877182

def w683223 : Prop :=
  w877182 →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → w825055 p n → ¬ p ^ 2 ∣ Nat.fib (w467014 p)) →
      w229696 → w870004

end w439130.w409989
