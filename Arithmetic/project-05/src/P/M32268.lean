module
public import P.M66058

@[expose] public section

namespace w439130.w409989.w451509

def w366695 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, w439628 c k ≤ x → w938845 k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def w377743 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, w902561 c → w255803 → w876946 →
    w811959 → w431022 → w366695 c

def w794435 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, w439628 c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (w159980 k : ℝ) * x / (t : ℝ) ^ k

def w158742 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, w366695 c → w999109 → w830738 →
    w395113 → w794435 c

def w714614 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | w439628 c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (w159980 k : ℝ) * N / (t : ℝ) ^ k

def w895276 : Prop := ∀ c : ℕ → ℕ → ℕ, w794435 c → w714614 c

end w439130.w409989.w451509
