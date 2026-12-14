module
public import P.M71087

@[expose] public section

namespace w387988.w304991

open w351061 MeasureTheory

def w160820 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def w102580 (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def w825106 (A B : ℤ) : ℕ :=
  ∏ p ∈ (w160820 A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def w326043 (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def w753557 (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def w669077 (A B : ℤ) : ℤ := 4 * A ^ 3 / (w753557 A B : ℤ)

def w802660 (A B : ℤ) : ℤ := 27 * B ^ 2 / (w753557 A B : ℤ)

def w386036 (A B : ℤ) : ℤ := w669077 A B + w802660 A B

def w884578 (A B : ℤ) : ℕ × ℕ :=
  if 0 < w669077 A B then ((w669077 A B).natAbs, (w802660 A B).natAbs)
  else if 0 < w386036 A B then ((w386036 A B).natAbs, (w669077 A B).natAbs)
  else ((w802660 A B).natAbs, (w386036 A B).natAbs)

def w756046 (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ w669077 A B * w802660 A B * w386036 A B, p

def w313913 (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (w160820 A B : ℚ)

def w444937 (A B : ℤ) : ℕ := max (w313913 A B).num.natAbs (w313913 A B).den

def w706682 (X Z : ℝ) (A B : ℤ) : Prop :=
  w102580 A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ w160820 A B ≠ 0 ∧
    (w825106 A B : ℝ) ≤ X ∧ Z ≤ (w326043 A B : ℝ)

def w844503 (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def w502418 (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ w844503 σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def w521684 (σ : ℤ) : ℝ := (volume (w844503 σ 1)).toReal

noncomputable def w304640 (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ w844503 σ X}).toReal

noncomputable def w674272 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def w866074 (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * w160820 q.1 q.2 ∧ ((σ * w160820 q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def w043280 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)

def w381151 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (w856042 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def w083737 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (w856042 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def w452801 : ℕ := 2 ^ 12 * 3 ^ 14

def w843416 (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def w882403 (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * w452801) ^ 8)

def w549015 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * w452801 * w843416 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    w882403 K

def w816018 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  w549015 K C n * (1 + w452801 * w882403 K + 36 * (n + 1))

def w096023 (n : ℕ) : ℕ := 104 * w843416 (3 * n + 2) ^ 3

def w768112 (C : ℕ → ℕ) (n : ℕ) : ℕ := w096023 n + 9 + C n

def w868402 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def w733990 (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end w387988.w304991
