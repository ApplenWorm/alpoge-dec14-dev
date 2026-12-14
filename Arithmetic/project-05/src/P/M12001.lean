module
public import P.M83014

@[expose] public section

namespace w387988

open w351061 Real Polynomial

def w087594 {A B : ℤ} : w131508 A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def w329884 {A B : ℤ} (S : Finset ℕ) : w131508 A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def w691058 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, w896388 (n • P) → n.natAbs ≤ N

def w750222 : Prop := w905640 → w446045 → w691058

def w397571 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), w329884 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / w444119 A B)

def w511070 : Prop := w905640 → w443143 → w397571

def w389971 : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ w087594 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ w087594 (m • P)

def w518674 : Prop :=
  w730848 → w311496 → w750222

def w631575 : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + w444119 A B + ∑ p ∈ S, Real.log p)

def w166655 : Prop := w443143 → w631575

def w339420 : Prop :=
  w730848 → w311496 → w631575 → w905640 → w397571

def w308175 : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def w735395 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (w856042 x.den) + C * w444119 A B

def w747254 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : w131508 A B,
    p ∣ w087594 P → p ∣ w087594 Q → p ∣ w087594 (-P) ∧ p ∣ w087594 (P + Q)

def w673142 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ w087594 (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ w087594 (m • P)) →
      w856042 (w087594 (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, w087594 ((n / l) • P)

def w397641 : Prop := w747254 → w308175 → w673142

def w049168 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def w396819 : Prop :=
  w730848 → w311496 → w735395 → w673142 → w049168 →
    w905640 → w389971

end w387988
