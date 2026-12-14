module
public import P.M48776

@[expose] public section

namespace w387988

open w351061

def w877464 : Prop := ∀ m : ℕ, w856042 m = UniqueFactorizationMonoid.radical m

def w443720 : Prop :=
  (∀ m n : ℕ, w856042 (m * n) ≤ w856042 m * w856042 n) ∧ (∀ m k : ℕ, 0 < k → w856042 (m ^ k) = w856042 m) ∧
    (∀ m : ℕ, 0 < m → w856042 m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → w856042 m ≤ w856042 n)

def w418395 : Prop := ∀ k n : ℕ, w223414 k n → w856042 n ^ k ≤ n

def w178581 : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → w856042 m ≤ 4 ^ y

def w084471 : Prop := ∀ ε K K' : ℝ, K ≤ K' → w481361 ε K → w481361 ε K'

def w509468 : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def w870577 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def w502391 : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def w801756 : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def w757707 : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def w602980 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def w804813 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def w170786 (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (w325333 (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def w659009 (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((w325333 (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def w052222 (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → w223414 p u.natAbs → w223414 q v.natAbs → w223414 r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def w511976 (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, w856042 (x + i) = w856042 (y + i)) → (y : ℝ) ≤ K ^ 2

def w523671 (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def w153163 (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def w742367 (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / w804813 (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def w213087 (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def w268348 (K : ℝ) : Prop :=
  ∀ n : ℕ, w958142 n → w958142 (n + 1) → w958142 (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def w919875 (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * w325333 ((a : ℤ) ^ n + b)) ^ (1 + ε)

def w376569 (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * w325333 ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def w432191 (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * w856042 (Nat.fib n)) ^ (1 + ε)

def w484850 (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def w356243 (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def w233173 (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → w856042 a = w856042 (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def w547639 (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def w179773 (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((w856042 (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def w824110 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → w481361 ε K → w170786 ε K

def w269556 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → w170786 ε K → w659009 ε K

def w345008 : Prop :=
  w443720 → w418395 → ∀ ε K : ℝ, 0 < ε → w170786 ε K → w052222 ε K

def w110339 : Prop := w443720 → ∀ K : ℝ, w481361 (1 / 2) K → w511976 K

def w683600 : Prop :=
  w443720 → w178581 → ∀ ε K : ℝ, 0 < ε → w481361 ε K → w523671 ε K

def w241412 : Prop :=
  w443720 → w178581 → ∀ ε K : ℝ, 0 < ε → w170786 ε K →
    w153163 ε K

def w835277 : Prop :=
  w443720 → w418395 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → w481361 ε K → w742367 ε K

def w807307 : Prop :=
  w443720 → w418395 → ∀ K : ℝ, w481361 (1 / 6) K → w268348 K

def w233130 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → w170786 ε K → w919875 ε K

def w382419 : Prop :=
  w443720 → w178581 → ∀ ε K : ℝ, 0 < ε → w170786 ε K → w376569 ε K

def w407305 : Prop :=
  w443720 → w801756 → ∀ ε K : ℝ, 0 < ε → w170786 ε K → w432191 ε K

def w966304 : Prop :=
  w443720 → ∀ K : ℝ, w481361 (1 / 17) K → w484850 K

def w735016 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → w170786 ε K → w356243 ε K

def w765345 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → w481361 ε K → w233173 ε K

def w353469 : Prop :=
  w178581 → ∀ ε K : ℝ, 0 < ε → w481361 ε K → w547639 ε K

def w237056 : Prop :=
  w443720 → ∀ ε K : ℝ, 0 < ε → w481361 ε K → w179773 ε K

def w230425 : Prop := w877464 → w053818

def w005228 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, w659009 ε K) → v105062

def w286756 : Prop := (∃ K, w659009 (1 / 11) K) → w825945

def w649360 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, w659009 ε K) → w405556

def w096448 : Prop := w509468 → (∃ K, w052222 (1 / 83) K) → w799850

def w505172 : Prop := w799850 → w902735

def w542474 : Prop := (∃ K, w052222 (1 / 6) K) → w480749

def w201659 : Prop := (∃ K, w511976 K) → w221522

def w042258 : Prop := (∃ ε K : ℝ, w523671 ε K) → w365078

def w826891 : Prop :=
  w870577 → w502391 → (∀ ε : ℝ, 0 < ε → ∃ K, w153163 ε K) →
    w065701

def w526055 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, w742367 ε K) → ∀ a : ℕ, 2 ≤ a → w213087 a

def w485863 : Prop :=
  w757707 → (∀ a : ℕ, 2 ≤ a → w213087 a) → w265555

def w489803 : Prop := (∃ K, w268348 K) → w314541

def w946799 : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, w919875 ε K) → w323492

def w644196 : Prop := w418395 → w323492 → w961007

def w227385 : Prop :=
  w418395 → (∃ K, w376569 (1 / 4) K) → w267395

def w669388 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, w432191 ε K) → w458581

def w971463 : Prop := w418395 → w458581 → w627102

def w637755 : Prop := w418395 → w458581 → w850182

def w251897 : Prop := (∃ K, w484850 K) → w903775

def w851227 : Prop := (∃ K, 0 < K ∧ w356243 (1 / 4) K) → w626820

def w090206 : Prop := w626820 → w867616

def w811112 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, w233173 ε K) → w437494

def w402136 : Prop := (∃ ε K : ℝ, 0 < ε ∧ w547639 ε K) → w275567

def w072530 : Prop := w602980 → w323492 → w441460

end w387988
