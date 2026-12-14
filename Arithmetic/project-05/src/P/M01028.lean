module
public import P.M32268
public import P.M04600

@[expose] public section

namespace w439130.w409989.w451509

open Filter Topology

def w784078 : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ w653881 m ∧ w653881 m ≤ m

def w847596 : Prop := w999109 → w784078

def w401511 : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    w932504 A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < w653881 m, (w653881 m : ℝ) ^ A) / N

def w294810 : Prop := w817536 → w784078 → w401511

def w653947 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < w653881 m, (w653881 m : ℝ) ^ A ≤
      (w439628 c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (w159980 (a + 2) : ℝ)) * N / G

def w906384 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, w714614 c → w863441 → w784078 → w395113 →
    w653947 c

def w616660 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, w414469 c a j ≤ N →
    w414469 c a j ≤ N' → |w932504 A N - w932504 A N'| ≤ 1 / ((j : ℝ) + 1)

def w934994 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, w401511 → w653947 c → w531007 → w616660 c

def w765974 : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def w030449 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (w414469 c)

end w439130.w409989.w451509
