module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

section Defs
variable {F : Type} [Field F] [NumberField F]

def w113246 (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def w967160 (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ w113246 a b c p.1}

def w557612 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def w011551 {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def w285537 {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def w246712 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def w593331 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b c).encard ≤ N

def w847054 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (w967160 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def w601448 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b (c : F)).encard ≤ N

def w462778 : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def w014296 : Prop := ∀ n, 3 ≤ n → ∀ φ : ℤ[X], w285537 n (φ.map (Int.castRingHom ℚ)) → ∃ N : ℕ,
  ∀ m : ℤ, {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

def w454826 : Prop := ∀ n, 4 ≤ n → ∀ d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (φ : F[X]) (m : F), w285537 n φ → m ≠ 0 → {p : F × F | w011551 n φ p.1 p.2 = m}.encard ≤ N

def v918386 : Prop :=
  ((w389554 {1} fun C L => C * (1 + L)) → w246712 ∧ w462778 ∧ w014296) ∧
  ((∀ d, w389554 {d} fun C L => C * (1 + L)) → w593331) ∧
  ((w389554 Set.univ fun C L => C * (1 + L)) → w847054) ∧
  ((∀ d, w389554 {d} fun C L => L + C) → w601448) ∧ (w944194 → w454826)

def w707490 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (φ : k[X]) (m : k), 0 < n → m ≠ 0 →
  Squarefree φ → 0 < φ.natDegree → ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K) (D : Derivation k K K),
    w030724 k K ∧ w887255 (C (C m) * X ^ n - C φ) t y ∧ D t = 1

def w973889 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (φ : k[X]) (m : k)
  (t y : K), 4 ≤ n → m ≠ 0 → w285537 n φ → w030724 k K → w887255 (C (C m) * X ^ n - C φ) t y →
    2 ≤ w236986 k K

def w126154 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → x ≠ 0 → y ≠ 0 → 3 * x ^ 2 + a ≠ 0 →
    (∀ μ : ℝ, w (y / x) ≤ μ → w ((3 * x ^ 2 + a) / 2 / y) ≤ μ → w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ μ →
      w326854 w 1 (3 * x) (μ ^ 2) ∧ w326854 w 3 (3 * a) (μ ^ 4) ∧ w326854 w 13 (27 * b) (μ ^ 6)) ∧
    (IsNonarchimedean w → w 6 = 1 → w a ≤ 1 → w b ≤ 1 → w x ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      (w y = 1 ∧ (w x = 1 ∨ w (x + 1) = 1)) ∨ (w ((3 * x ^ 2 + a) / 2) = 1 ∧ w (y + 1) = 1))

def w127424 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
  y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    0 ≤ w557612 a b x ∧ ht x + ht y ≤ C * (1 + ht a + ht b + w557612 a b x) ∧
    (∀ u : F, u ≠ 0 → w557612 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = w557612 a b x) ∧
    ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + w557612 a b x) ∧
    ∀ (E : Type) [Field E] [NumberField E] (f : F →+* E), w557612 (f a) (f b) (f x) = w557612 a b x

def w106776 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (T : Set (F × F)), finrank ℚ F = d → c ≠ 0 →
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace F, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) → N < T.encard →
      ∃ p ∈ T, w557612 a b p.1 ≤ η * (ht a + ht b + ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + N

def w883624 : Prop := ∀ n, 3 ≤ n → ∃ C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ), w285537 n (φ.map (Int.castRingHom ℚ)) →
  (∀ i, |φ.coeff i| ≤ H) → ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ C * H ^ C ∧ ∀ x y : ℤ,
    (IsCoprime x y → ∀ q : ℤ, q ∣ w011551 (n - 1) φ.derivative x y →
      q ∣ w011551 (n - 1) (n • φ - X * φ.derivative) x y → q ∣ R) ∧
    max |x| |y| ^ (n - 1) ≤ C * H ^ C *
      max |w011551 (n - 1) φ.derivative x y| |w011551 (n - 1) (n • φ - X * φ.derivative) x y|

def w996544 : Prop := ∀ n, 3 ≤ n → ∀ r : ℕ, ∃ N : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ) (T : Set (ℤ × ℤ)),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → m ≠ 0 →
    (∀ p ∈ T, w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) → N < T.encard →
      ∃ p ∈ T, max |p.1| |p.2| ^ r ≤ N * H ^ N * |m|

def w137232 : Prop := w394520 → w389901 → w187995 → w973889
def w556043 : Prop := v234420 → w707490 → w692618 → w480386 → v665907.w260402 → w126154 →
  w127424 → ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → v298554 𝒟 err → w106776 𝒟 err
def w102557 : Prop := w127424 → w643253 → ∀ d, (w106776 {d} fun C L => C * (1 + L)) →
  ∀ (F : Type) [Field F] [NumberField F] (c : F), finrank ℚ F = d → c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b c).encard ≤ N
def w245149 : Prop :=
  (∃ N : ℕ, ∀ a b : ℚ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b 1).encard ≤ N) → w246712
def w029249 : Prop := w127424 → (w106776 Set.univ fun C L => C * (1 + L)) → w847054
def w145914 : Prop := w127424 → w643253 → (∀ d, w106776 {d} fun C L => L + C) → w601448
def w331778 : Prop := v234420 → w707490 → w692618 → w480386 → v665907.w260402 → w883624 →
  (v298554 {1} fun C L => C * (1 + L)) → w996544
def w625066 : Prop := w996544 → w462778 ∧ w014296
def w164020 : Prop := w707490 → w973889 → w944194 → w454826

end w387988.Integral
