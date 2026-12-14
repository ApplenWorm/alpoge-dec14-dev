module
public import P.M34241

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

def w417253 : Prop :=
  ∀ (f : ℤ[X]) (n X : ℕ), 1 ≤ n →
    |(w838816 f n X : ℝ) - X * w576438 f n / n| ≤ w576438 f n

def w146379 : Prop :=
  ∀ (f : ℤ[X]) (a b : ℕ), a.Coprime b → w576438 f (a * b) = w576438 f a * w576438 f b

def w115496 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + w * derivative f = C D

def w019064 : Prop :=
  ∀ (f : ℤ[X]) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → w576438 f p ≤ f.natDegree

def w931556 : Prop :=
  ∀ (f u w : ℤ[X]) (D : ℤ), u * f + w * derivative f = C D → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
    ∀ j : ℕ, 1 ≤ j → w576438 f (p ^ j) ≤ w576438 f p

def w469114 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ k →
    ∃ C : ℕ, ∀ d : ℕ, Squarefree d → w576438 f (d ^ k) ≤ C * f.natDegree ^ d.primeFactors.card

def w061265 : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (r : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε

open scoped Classical in
def w940561 : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 → n.natAbs ≤ B →
    ∑ d ∈ Finset.Icc 1 B with ((d : ℕ) : ℤ) ^ k ∣ n, ArithmeticFunction.moebius d = if w687730 k n then 1 else 0

open scoped Classical in
def w342585 : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 →
    {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n}.card ≤ 2 ^ n.natAbs.primeFactors.card

def w486372 : Prop :=
  ∀ d Y Z : ℕ, 1 ≤ Y → Y < d → (∀ p ∈ d.primeFactors, p ≤ Z) → ∃ e, e ∣ d ∧ Y < e ∧ e ≤ Y * Z

def w217015 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, ∀ Y Z : ℕ, 1 ≤ Y → ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ C * (Y : ℝ) ^ (1 - s)

def w272495 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (C ε : ℝ), 2 ≤ k → 0 < ε → ε < 1 →
    (∀ d : ℕ, Squarefree d → (w576438 f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) →
      ∃ C' : ℝ, ∀ Y : ℕ, 1 ≤ Y →
        |w651094 f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k| ≤
          C' * (Y : ℝ) ^ (1 + ε - k)

open scoped Classical in
def w152898 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k → f ≠ 0 →
    |(w341782 f k X : ℝ) - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X| ≤
      Y * f.natDegree + ∑ m ∈ Finset.Icc 1 X with
        (f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)),
        (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card

open scoped Classical in
def w708700 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 2 ≤ k → 1 ≤ Y →
    {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)}.card ≤
      w233150 f X + ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, w838816 f (e ^ 2) X

def w804859 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X -
        X * ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k| ≤
      ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (w576438 f (d ^ k) : ℝ)

def w771062 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 2 ≤ k → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (w233150 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ C : ℝ, ∀ X : ℕ, |(w341782 f k X : ℝ) - w651094 f k * X| ≤ C * (X : ℝ) ^ (1 - η / 2)

open scoped Classical in
def w053390 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∃ C : ℝ, ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end w439130.w859866
