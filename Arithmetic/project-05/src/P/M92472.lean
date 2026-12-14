module
public import P.M73343
public import P.M23405

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

def w669668 (k : ℕ) : ℕ := (3600 * k) ^ 2

def w122845 (C : ℕ) : ℕ := 27 * (48 * C + 101)

def w266310 (k : ℕ) : ℕ := 2 ^ (w122845 (w669668 k) + 2)

def w723385 (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / w804813 (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def w904564 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n}.ncard : ℝ)

def w464494 (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (w467014 p)}.ncard : ℝ)

def w775613 : Prop :=
  w418395 → ∀ k : ℕ, w432191 (1 / 64) k → w723385 (w669668 k)

def w751922 : Prop :=
  ∀ C : ℕ, w723385 C → w824480 → w030325 → w229696 →
    w904564 (w122845 C)

def w413266 : Prop :=
  ∀ N₀ : ℕ, w904564 N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → w825055 p n → ¬ p ^ 2 ∣ Nat.fib (w467014 p)) →
      w229696 → w464494 10 (2 ^ (N₀ + 2))

def w677608 : Prop := Computable w266310

end w439130.w409989.w451509
