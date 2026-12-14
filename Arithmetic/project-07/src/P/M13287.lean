module
public import P.M50868

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584
open w439130.w979832.Pair

def w501943 (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, w248526 x = m ∧ w013086 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def w975456 (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * w124985 (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def w652078 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, w248526 x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def w263225 : Prop := w878810 → w844568 → ∀ m₀, w501943 m₀ → w825774 (w975456 m₀)

def w504794 : Prop := ∀ m₀, w825774 (w975456 m₀) → w652078 fun n => ⌈w975456 m₀ (1 / (n + 1))⌉₊

theorem w231030 (divisors : w878810) (w497879 : w844568) (m₀ : ℝ → ℕ) (small : w501943 m₀)
    (w850483 : w263225) (w373776 : w504794) : w652078 fun n => ⌈w975456 m₀ (1 / (n + 1))⌉₊ :=
  w373776 m₀ (w850483 divisors w497879 m₀ small)

end w439130.w979832.w993584
