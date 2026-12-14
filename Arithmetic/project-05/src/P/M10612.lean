module
public import P.M95130
public import P.M15260
public import P.M91011
public import P.M44073

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w404643 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (w856042 b.natAbs : ℝ)

def w208230 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def w016683 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def w994107 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ w707597 t.2.1}.Finite

def w964803 : Prop := w043987 → w404643

def w920249 : Prop := w043987 → w208230

def w663159 : Prop := w043987 → w016683

def w211583 : Prop := w043987 → w994107

def w010284 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → w808530 f a b ≠ 0 → d * y ^ m = w808530 f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def w387089 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def w529077 : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ w808530 f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = w808530 f q.1 q.2}.Finite

open Classical in
def w519087 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = w808530 f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def w180767 : Prop := w043987 → w010284

def w876525 : Prop := w043987 → w387089

def w348246 : Prop := w043987 → w529077

def w312876 : Prop := w043987 → w519087

def w321381 (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def w984138 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (w856042 (w321381 k n) : ℝ)

def w633705 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (w345509 (w321381 k n) : ℝ)

def w351162 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ w707597 (w321381 k n : ℤ)}.Finite

def w185194 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ w707597 (n.choose k : ℤ)}.Finite

def w821135 : Prop := w043987 → w984138

def w320947 : Prop := w043987 → w633705

def w742849 : Prop := w043987 → w351162

def w791632 : Prop := w043987 → w185194

def w197726 : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, w856042 (q.1.1 + i * q.1.2) = w856042 (q.2.1 + i * q.2.2)}.Finite

def w193061 : Prop := w043987 → w197726

def w880305 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (w856042 (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def w341827 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (w856042 (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def w920080 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def w220864 : Prop := w043987 → w880305

def w149053 : Prop := w043987 → w341827

def w779739 : Prop := w043987 → w920080

def w290523 : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def w471606 : Prop := w586998 → w290523

def w571594 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w148867 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def w862640 (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * w862640 P Q (n + 1) - Q * w862640 P Q n

def w384481 : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | w707597 (w862640 P Q n)}.Finite

def w744841 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w607939 F → w571594 F

def w077876 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w607939 F → w148867 F

def w351250 : Prop := v419420 → w384481

def w262358 : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (w856042 k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def w962308 : Prop := w672218 → w262358

end w387988
