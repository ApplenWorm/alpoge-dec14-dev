module
public import P.M54363

@[expose] public section

namespace w387988.w304991

open w351061 MeasureTheory

def w836406 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (w844503 σ 1) ≠ ⊤ ∧ 0 < w521684 σ ∧ w521684 σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (w844503 σ X)).toReal = w521684 σ * X ^ ((5 : ℝ) / 6)

def w748023 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ w844503 σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def w073832 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * w160820 A B ∧ ((σ * w160820 A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * w160820 A B ∧ ((σ * w160820 A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      w304640 σ X A| ≤ 2

def w595757 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        w304640 σ X A - (volume (w502418 σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def w169936 : Prop := ∀ (σ : ℤ) (X Z : ℝ), (w866074 σ X Z).Finite

def w114769 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((w866074 σ X Z).ncard : ℕ) : ℝ) - (volume (w502418 σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def w392120 : Prop := w073832 → w595757 → w169936 → w114769

def w607627 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ w866074 σ X Z ∧ w102580 q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((w866074 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def w355337 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / w674272| ≤
      1 / (M : ℝ) ^ 9

def w010998 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ w866074 σ X (X ^ 2) ∧ w102580 q.1 q.2}.ncard : ℕ) : ℝ) -
        w521684 σ / w674272 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * w521684 σ + 20) * X ^ ((2 : ℝ) / 3)

def w315709 : Prop :=
  w836406 → w748023 → w114769 → w169936 → w607627 →
    w355337 → w010998

def w764221 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w102580 q.1 q.2 ∧ 0 < σ * w160820 q.1 q.2 ∧
      ((σ * w160820 q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def w921370 : Prop := ∀ C : ℕ → ℕ, w711870 C → w764221 C

def w153547 : Prop :=
  ∀ C : ℕ → ℕ, w010998 → w836406 → w169936 → w764221 C →
    w720051 (w733990 C)

end w387988.w304991
