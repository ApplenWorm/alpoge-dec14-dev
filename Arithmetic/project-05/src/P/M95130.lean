module
public import P.M42899
public import P.M24050

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w152246 : Prop := v419420 → w194214

def w366731 : Prop := w162257 → w814531

def w568676 : Prop := ∀ (F : Type) [Field F] [NumberField F], w607939 F → w368095 F

def w686732 : Prop := w194214 → w043987

def w643302 (F : Type) [Field F] [NumberField F] (δ B : ℝ) : Prop :=
  ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * (w647290 y + B)

def w734400 (f : ℚ[X]) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), w643302 F δ B → w958199 F f ε (B + C)

def w619906 : Prop := ∀ f : ℚ[X], f.Separable → w734400 f

def w166684 {F : Type} [Field F] [NumberField F] (y : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w303577 (f : ℚ[X]) : ℕ := {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.ncard

def w730685 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ B : ℝ), 0 ≤ δ → w643302 F δ B → -log 2 ≤ B

def w024095 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → w166684 y ≤ ht y

def w813360 : Prop :=
  ∀ p q : ℚ[X], IsCoprime p q → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q ≠ 0 →
    |ht (aeval x p / aeval x q) - ((max p.natDegree q.natDegree : ℕ) : ℝ) * ht x| ≤ c

def w715564 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), n ≠ 0 →
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : (n : 𝓞 F) ∈ v.asIdeal), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      ≤ log n

def w585986 : Prop :=
  ∀ f g : ℚ[X], f ≠ 0 → g ∣ f → ∀ ε : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    -log 2 ≤ B → w958199 F f ε B → w958199 F g ε (B + C)

def w680394 : Prop :=
  ∀ l : Finset ℚ, 2 ≤ l.card → ∃ a c : ℚ → ℕ, (∀ i ∈ l, a i = 0 ∨ c i = 0) ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree = (∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree ∧
    (∏ i ∈ l, (X - Polynomial.C i) ^ a i) ≠ ∏ i ∈ l, (X - Polynomial.C i) ^ c i ∧
    ((∏ i ∈ l, (X - Polynomial.C i) ^ a i) - ∏ i ∈ l, (X - Polynomial.C i) ^ c i).natDegree + l.card =
      (∏ i ∈ l, (X - Polynomial.C i) ^ a i).natDegree + 1

def w971506 : Prop :=
  ∀ (c : ℚ) (l : Finset ℚ), c ≠ 0 → w734400 (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i))

def w847558 : Prop :=
  ∀ p g : ℚ[X], 1 ≤ p.natDegree → g.Separable → (∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) →
    ∃ G : ℚ[X], g.comp p = derivative p * G ∧ G.Separable ∧ ∃ N : ℕ, g.comp p ∣ G ^ N

def w443743 : Prop :=
  ∀ p g G : ℚ[X], 1 ≤ p.natDegree → g.comp p = derivative p * G → G ≠ 0 → (∃ N : ℕ, g.comp p ∣ G ^ N) →
    w734400 g → w734400 G

def w632361 : Prop :=
  ∀ f : ℚ[X], f.Separable → w303577 f = 0 →
    ∃ (c : ℚ) (l : Finset ℚ), c ≠ 0 ∧ f = Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)

def w150445 : Prop :=
  ∀ f : ℚ[X], f.Separable → 0 < w303577 f → ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ g.Separable ∧
    w303577 g < w303577 f ∧ g.comp p = derivative p * G ∧ G ≠ 0 ∧
    (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G

def w554633 : Prop :=
  w024095 → w813360 → w715564 → w730685 → w680394 → w971506

def w780265 : Prop := w024095 → w813360 → w715564 → w585986

def w949175 : Prop :=
  w024095 → w813360 → w715564 → w730685 → w443743

def w689424 : Prop := w847558 → w150445

def w323832 : Prop :=
  w730685 → w585986 → w971506 → w443743 → w632361 → w150445 → w619906

def w972858 : Prop := w619906 → w152246

def w012766 : Prop := w619906 → w366731

def w759448 : Prop := w619906 → w568676

def w707597 (m : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m

def w345509 (m : ℕ) : ℕ := m.primeFactors.sup id

def w837410 (f : ℤ[X]) : ℕ :=
  {z : ℂ | (f.map (Int.castRingHom ℂ)).rootMultiplicity z = 1}.ncard

def w819816 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    w808530 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - ε) ≤ (w856042 (w808530 f a b).natAbs : ℝ)

def w966583 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℤ, n ≠ 0 →
    f.eval n ≠ 0 → c * |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (w856042 (f.eval n).natAbs : ℝ)

def w523275 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℤ,
    (N : ℤ) ≤ |n| → c * log |(n : ℝ)| ≤ (w345509 (f.eval n).natAbs : ℝ)

def w721004 : Prop :=
  ∀ f : ℤ[X], 3 ≤ w837410 f → {n : ℤ | f.eval n ≠ 0 ∧ w707597 (f.eval n)}.Finite

def w920976 : Prop :=
  {q : ℤ × ℤ | q.2 ≠ 0 ∧ IsCoprime q.1 q.2 ∧ ∀ k : ℕ, k < 5 → q.1 + k * q.2 ≠ 0 ∧ w707597 (q.1 + k * q.2)}.Finite

def w626247 : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (a : ℤ) (b : ℕ), 0 < b →
    c / (b : ℝ) ^ (2 + ε) ≤ |α - a / b|

def w497051 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → ℚ[X]) (m : ι → ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (∀ i, (f i).Separable) → Pairwise (fun i j => IsCoprime (f i) (f j)) → (∀ i, 1 ≤ m i) →
    2 < ∑ i, ((f i).natDegree : ℝ) * (1 - 1 / (m i : ℝ)) →
    {x : F | ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F x ≤ 1 → ∀ i,
      v.valuation F (aeval x (f i)) = 1 ∨ v.valuation F (aeval x (f i)) ≤ WithZero.exp (-(m i : ℤ))}.Finite

def w182815 (x y m n : ℕ) : Prop :=
  2 ≤ x ∧ x < y ∧ 3 ≤ n ∧ n < m ∧ ∑ i ∈ Finset.range m, x ^ i = ∑ i ∈ Finset.range n, y ^ i

def w051039 : Prop := {t : ℕ × ℕ × ℕ × ℕ | w182815 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite

def w823349 : Prop := w043987 → w819816

def w811217 : Prop := w043987 → w966583

def w963795 : Prop := w966583 → w523275

def w477104 : Prop := w043987 → w721004

def w529561 : Prop := w043987 → w920976

def w226789 : Prop := w043987 → w626247

def w172917 : Prop := ∀ (F : Type) [Field F] [NumberField F], w368095 F → w497051 F

def w991637 : Prop := w705132 → w721004 → w051039

end w387988
