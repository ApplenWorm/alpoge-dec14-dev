module
public import P.M99718
public import P.M78596

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

def w194875 (N : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def w284652 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F), c ≠ 0 →
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → G 0 < (w967160 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + G (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w089154 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b c).encard ≤ G (finrank ℚ F + H)

def w713787 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) →
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G (n + H) ∧
      (G n * H ^ G n < |m| → {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ G n)

def w145467 (G : ℕ → ℕ) : Prop := ∀ n, 4 ≤ n → ∀ (F : Type) [Field F] [NumberField F] (φ : F[X]) (m : F),
  w285537 n φ → m ≠ 0 → {p : F × F | w011551 n φ p.1 p.2 = m}.encard ≤ G (n + finrank ℚ F)

def w602133 : Prop := ∀ G G' : ℕ → ℕ, v383889 1 G G' →
  (w054166 G → w194875 (G' 0) ∧ w284652 G' ∧ w713787 G') ∧
    (w607234 G → w089154 G') ∧ (w174758 G → w145467 G')

def w568987 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    ht x + ht y ≤ 100 * (1 + ht a + ht b + w557612 a b x) ∧
      ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ 100 * (1 + w557612 a b x)

def w172136 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), w302460 N Q err →
  ∀ (k : ℕ) (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), Q (10 ^ 4 * (k + 1)) (finrank ℚ F) →
    c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) →
    (2 * N (10 ^ 4 * (k + 1)) + 20 : ℕ) < T.encard → ∃ p ∈ T, w557612 a b p.1 ≤ (ht a + ht b + ht c) / (k + 1) +
      2 * max 0 (err (10 ^ 4 * (k + 1)) (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + 10

def w009809 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (φ : ℤ[X]) (H : ℕ),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ G n * H ^ G n ∧
    ∀ x y : ℤ, (IsCoprime x y → ∀ q : ℤ, q ∣ w011551 (n - 1) φ.derivative x y →
      q ∣ w011551 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ G n * H ^ G n *
      max |w011551 (n - 1) φ.derivative x y| |w011551 (n - 1) (n • φ - X * φ.derivative) x y|

def w367045 (G : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → ∀ (r : ℕ) (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → G (n + r) < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ G (n + r) * H ^ G (n + r) * |m|

def w737514 : Prop := w126154 → w127424 → w568987 → w172136
def w967307 : Prop := w127424 → w568987 → w172136 → ∀ G G' : ℕ → ℕ, Lift G G' →
  w171614 G → w054166 G → w194875 (G' 0) ∧ w284652 G'
def w415966 : Prop := w127424 → w568987 → w172136 → ∀ G G' : ℕ → ℕ, Lift G G' →
  w171614 G → w607234 G → w089154 G'
def w739032 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w009809 G'
def w564194 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w009809 G → w054166 G → w367045 G'
def w277409 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w367045 G → w713787 G'
def w990150 : Prop := w707490 → w973889 → ∀ G G' : ℕ → ℕ, Lift G G' → w174758 G →
  w145467 G'

end w387988.Integral
