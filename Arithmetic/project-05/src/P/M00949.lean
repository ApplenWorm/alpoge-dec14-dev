module
public import P.M90039
public import P.M28414
public import P.M30877

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w252112 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 ∧
      ∃ u w : ℤ[X], u * f + w * derivative f = C (f.resultant (derivative f) f.natDegree (f.natDegree - 1))

def w442835 : Prop :=
  ∀ (f g : ℤ[X]) (m n B : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → (∀ i, |f.coeff i| ≤ (B : ℤ)) →
    (∀ i, |g.coeff i| ≤ (B : ℤ)) → |f.resultant g m n| ≤ (((m + n).factorial * B ^ (m + n) : ℕ) : ℤ)

def w211488 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (w786390 f.natDegree H : ℤ) ∧ u * f + w * derivative f = C D

def w549642 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      w576438 f (d ^ k) ≤ w405118 f.natDegree H k * f.natDegree ^ d.primeFactors.card

def w723824 : Prop :=
  ∀ r M n : ℕ, 1 ≤ M → 1 ≤ n →
    (r : ℝ) ^ n.primeFactors.card ≤ (w843416 r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ))

def w652990 : Prop :=
  ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 1 + 1 / (M : ℝ) ≤ s → ∀ Y Z : ℕ, 1 ≤ Y →
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (M : ℝ) * (Y : ℝ) ^ (1 - s)

def w690777 : Prop :=
  ∀ (f : ℤ[X]) (k K M : ℕ), 2 ≤ k → 2 ≤ M →
    (∀ d : ℕ, Squarefree d → (w576438 f (d ^ k) : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ (1 / (M : ℝ))) →
      ∀ Y : ℕ, 1 ≤ Y →
        |w651094 f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k| ≤
          2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k)

def w458506 : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      (w576438 f (d ^ k) : ℝ) ≤ ((w405118 f.natDegree H k * w843416 f.natDegree 100 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 / (100 : ℝ))

def w887859 : Prop :=
  ∀ (f : ℤ[X]) (H N : ℕ), 1 ≤ f.natDegree → 1 ≤ N → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
        (w008147 f.natDegree H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ)))

def w558093 : Prop := w750415 w839403

end w439130.w859866.w451509
