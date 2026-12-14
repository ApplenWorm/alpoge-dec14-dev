module
public import P.M22064

@[expose] public section

namespace w387988.w007212

open w387988.w304991

def w816764 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 →
    w825106 A B * w397755 A B = (w160820 A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (w397755 A B).factorization p = w670146 p A B ∧
      w670146 p A B + w059455 p A B = w907883 p A B ∧
      (w825106 A B).factorization p = w059455 p A B ∧
      (5 ≤ p → (w638880 p A B ↔ 1 ≤ w670146 p A B))

def w612830 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |w824164 n A B| ≤ 1 ∧
    (1 ≤ n → 0 < w828620 f n A B ∧ w828620 f n A B ≤ n)

def w342890 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      w996587 p e A B = w996587 p e A' B' ∧
      (w996587 p e A B ≠ 0 → w121017 f p e A B = w121017 f p e A' B')

def w102463 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      w824164 n A B = w824164 n A' B' ∧
      (w824164 n A B ≠ 0 → w828620 f n A B = w828620 f n A' B')

def w669350 : Prop := w342890 → w102463

def w991239 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → w824164 n A B ≠ 0 → n ∣ 36 * (w160820 A B).natAbs ^ 3) ∧
    ((36 * (w160820 A B).natAbs ^ 3).divisors.filter fun n => w824164 n A B ≠ 0).card ≤
      9 * 3 ^ (w825106 A B).primeFactors.card

def w839955 : Prop := w816764 → w505822 → w991239

def w818198 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), w160820 A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (w160820 A B).natAbs ^ 3).divisors,
        (w824164 n A B : ℝ) * φ (w828620 f n A B) =
      w869347 (w102580 A B) *
        φ (((|w160820 A B| : ℤ) : ℝ) / w481203 f A B)

def w323120 : Prop := w816764 → w505822 → w818198

def w904304 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, w160820 A B ≠ 0 →
    |w869347 (w102580 A B ∧ (w481203 f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w838486 f X n A B| ≤
      w869347 (w841056 f X Y A B) * (9 * 3 ^ (w825106 A B).primeFactors.card)

def w451728 : Prop :=
  w818198 → w991239 → w612830 → w904304

def w778025 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ w102580 A' B'

def w959324 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → w102580 A' B' →
    w160820 A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      w824164 n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * w397755 A' B' ^ 3 ∧
      w828620 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ w397755 A' B'

def w497797 : Prop := w816764 → w959324

def w708545 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, w841056 f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      w102580 A' B' ∧ w160820 A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * w825106 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (w397755 A' B' : ℝ) ^ 3 ∧
      (w825106 A B).primeFactors.card ≤
        (d * w825106 A' B').primeFactors.card

def w553070 : Prop :=
  w778025 → w959324 → w816764 → w708545

def w928260 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w102580 q.1 q.2 ∧ w160820 q.1 q.2 ≠ 0 ∧
      (w825106 q.1 q.2 : ℝ) ≤ X ∧ T < w397755 q.1 q.2) →
    (S.card : ℝ) ≤ w096023 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def w926035 : Prop :=
  w816764 → w563031 → ∀ C₁ C₂ : ℕ → ℕ, w711870 C₁ → w828967 C₂ →
    w928260 C₁ C₂

def w287802 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w841056 f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      w511098 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def w352979 : Prop :=
  w708545 → ∀ C₁ C₂ : ℕ → ℕ, w928260 C₁ C₂ → w287802 C₁ C₂

def w048402 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, w841056 f X Y A B →
    (3 : ℝ) ^ (w825106 A B).primeFactors.card ≤
      (w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def w086204 : Prop := w708545 → w757139 → w048402

def w975741 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w102580 q.1 q.2 ∧ w160820 q.1 q.2 ≠ 0 ∧
      (w825106 q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (w096023 n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def w722246 : Prop := w563031 → ∀ C : ℕ → ℕ, w711870 C → w975741 C

def w278365 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, w160820 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, w160820 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, w838486 f X n q.1 q.2 - w191135 * w571709 f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def w075487 : Prop := w018133 → w102463 → w612830 → w278365

def w582119 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, w551861 f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ w625010 f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          w191135 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, w571709 f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (w843416 n : ℝ) ^ 2 * w511098 C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def w272838 : Prop :=
  w904304 → w278365 → w169936 → w048402 →
    ∀ C₁ C₂ : ℕ → ℕ, w287802 C₁ C₂ → w582119 C₁ C₂

end w387988.w007212
