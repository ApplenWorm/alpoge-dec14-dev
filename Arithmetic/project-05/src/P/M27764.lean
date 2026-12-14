module
public import P.M23405
public import P.M94392
public import P.M19133

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

open scoped Nat

def w278045 (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def w667089 (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def w634564 (m k : ℕ) : ℕ := (1 + k * m) ^ k

def w255457 (m k K₀ : ℕ) : ℕ :=
  (1 + w634564 m k) *
    ((K₀ + 1) ^ k * (w634564 m k * k ^ k) ^ (k + 1)) ^ k

def w112405 (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def w559856 (m k K₀ : ℕ) : ℕ :=
  4 * w255457 m k K₀ * w112405 k ^ 2 + 2 * k ^ k

def w547443 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), w559856 m k (K (k - 1))

def w062807 (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (w345509 ((n ! : ℤ) + b).natAbs : ℝ)

def w057618 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * w345509 ((a : ℤ) ^ n + b).natAbs

def w676085 (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def w922052 (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ w559856 m k (K (k - 1))

end w439130.w409989.w451509
