module
public import P.M60889
public import P.M88652

@[expose] public section

namespace w439130.w409989.w451509

def w439628 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def w938845 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def w159980 (k : ℕ) : ℕ := 2 * w938845 k ^ k + 5 * (1200 * k) ^ k

def w890740 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def w543644 (z g m : ℕ) : Prop :=
  w890740 z m ∧ w890740 z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ w890740 z (m + i)

def w480848 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def w482472 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * w159980 (a + 2)) * (j + 1) + 1

def w414469 (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * w439628 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (w482472 a j + 1),
      w480848 g (2 * (j + 1) * w482472 a j ^ (a + 1))

end w439130.w409989.w451509
