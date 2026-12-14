module
public import P.M98151

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real w387988

def w773907 (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(w240557 f k N L : ℝ) - w378734 f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def w335245 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K →
    w773907 (w537312 K)

def w381551 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      w057405 f.natDegree H k ≤ w378734 f k

def w000181 (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ w074685 k (f.eval m)

def w120626 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K →
    w000181 (w146181 K)

open scoped Classical in
def w255155 (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def w053017 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K →
    w255155 (w912480 K)

def w595711 (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def w714994 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K →
    w595711 (fun a => w912480 K a 1)

def w553778 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        w537312 K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w146181 K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => w912480 K x.1 x.2)

def w951455 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (w214784 f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def w078378 : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (w288471 f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((w288471 f J l).coeff i : ℝ)| ≤
        w055550 f.natDegree H J l

def w262831 : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((w288471 f J (w363746 H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def w614786 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * w363746 H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * w363746 H : ℕ))} ≤
          w502540 K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def w494466 : Prop :=
  w078378 → w262831 → w614786

def w690777 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, w214784 f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - w378734 f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - w378734 f k ≤
          (f.natDegree : ℝ) / z

def w455329 : Prop := w951455 → w232473 → w690777

open scoped Classical in
def w375783 : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (w073897 f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def w779888 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, w437712 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, w186176 K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ w429284 f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def w006311 : Prop :=
  w951455 → w332282 → w014649 → w614786 →
    w779888

def w161925 : Prop :=
  w690777 → w375783 → w779888 → w335245

def w392431 : Prop :=
  w951455 → w232473 → w381551

def w393288 : Prop :=
  w335245 → w381551 → w120626

def w335979 : Prop :=
  w335245 → w201488 → w053017

def w650893 : Prop :=
  w053017 → w714994

end w387988.w703637
