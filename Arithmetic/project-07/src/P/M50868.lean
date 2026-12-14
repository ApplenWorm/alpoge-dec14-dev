module
public import P.M93758

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584
open w439130.w979832.Pair

def w825774 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, w248526 x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def w455141 : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, w248526 x = m ∧ w013086 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def w844568 : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ w189907 : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, w248526 x = m → w248526 y = m → w189907 x = w189907 y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, w248526 x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image w189907).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def w184248 : Prop := w878810 → w844568 → w455141 → ∃ C : ℝ → ℝ, w825774 C

theorem w470260 (divisors : w878810) (w497879 : w844568) (small : w455141) (w730013 : w184248) :
    ∃ C : ℝ → ℝ, w825774 C :=
  w730013 divisors w497879 small

end w439130.w979832.w993584
