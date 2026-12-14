module
public import P.M21419
public import P.M12001
public import P.M79126

@[expose] public section

namespace w387988

open w351061 Real Polynomial

def w491193 (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (w856042 (b * w808530 f a b).natAbs : ℝ)

def w213732 (N : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, w896388 (n • P) → n.natAbs ≤ N

def w205847 (C : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), w329884 S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / w444119 A B)

def w614345 (N : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ w087594 (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ w087594 (m • P)

def w912556 (K c : ℕ) : ℕ := (c + w004530) * w531394 K

def w572541 (K c : ℕ) : ℕ := (7 * c + w004530) * w531394 K

def w716031 (K E : ℕ) : ℕ := 2 * (8 * w531394 K * (2 * E + 20) + 1) + 1

def w312518 : Prop :=
  ∀ K c : ℕ, w168928 (1 / 50) K → w157527 c →
    w213732 (w912556 K c)

def w730540 : Prop :=
  ∀ K c : ℕ, w168928 (1 / 50) K → w929200 1 3 {2} c →
    w205847 (w572541 K c)

def w657179 : Prop :=
  ∀ K E : ℕ, w168928 (1 / 50) K → w491193 E →
    w614345 (w716031 K E)

def w273175 : Prop :=
  Computable₂ w912556 ∧ Computable₂ w572541 ∧
    Computable₂ w716031

def w967369 (c : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + w444119 A B + ∑ p ∈ S, Real.log p)

def w474953 (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (w856042 x.den) + C * w444119 A B

def w499345 : Prop :=
  ∀ c D : ℕ, w730848 → w428677 w004530 → w615107 (1 / (D : ℝ)) →
    w157527 c → w213732 ((c + w004530) * D)

def w728832 : Prop :=
  ∀ c : ℕ, w929200 1 3 {2} c → w967369 (2 * c)

def w083405 : Prop :=
  ∀ c D : ℕ, w730848 → w428677 w004530 →
    w967369 (2 * c) → w615107 (1 / (D : ℝ)) →
      w205847 ((7 * c + w004530) * D)

def w027256 : Prop :=
  ∀ E : ℕ, w308175 → w491193 E → w474953 (1 / 16) (E + 2)

def w800279 : Prop :=
  ∀ D E : ℕ, w730848 → w428677 w004530 →
    w474953 (1 / 16) (E + 2) → w673142 → w049168 →
      w615107 (1 / (D : ℝ)) →
        w614345 (2 * (8 * D * (2 * E + 20) + 1) + 1)

end w387988
