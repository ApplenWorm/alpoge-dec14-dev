module
public import P.M27145
public import P.M42899

@[expose] public section

noncomputable section

namespace w387988

open NumberField Height IsDedekindDomain Real Module MvPolynomial w351061

def w816834 (x : ℚ) : ℕ := max x.num.natAbs x.den

def w639313 (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def w612997 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def w301736 (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (w301736 φ i)

def w668630 (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (w301736 φ k) ≠ (α : ℂ)

def w449159 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        w808530 f a b ≠ 0 → w808530 g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (w856042 (b * w808530 f a b * (b' * w808530 g a' b')).natAbs : ℝ)

def w100513 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((w816834 x : ℝ) * w816834 x') ^ ε

def w163120 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (w639313 f).toAffine.Point) (Q : (w639313 g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![w612997 (n • P), w612997 (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (w612997 (n • P)).den (w612997 (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def w827072 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((w816834 x : ℝ) * w816834 u) ^ ε

def w237678 : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * w856042 (x.num * x.den * (x'.num * x'.den)).natAbs * ((w816834 x : ℝ) * w816834 x') ^ ε

def w889040 : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, w668630 φ α → w668630 ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((w301736 φ n).eval x₀ : ℤ) : ℚ), (((w301736 ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((w301736 φ n).eval x₀ - α) ((w301736 ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def w489242 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              w856042 (f.eval a * g.eval a').natAbs

def w685590 : Prop := w477406 → w449159

def w097395 : Prop := w477406 → w100513

def w965578 : Prop := w477406 → w163120

def w838829 : Prop := w477406 → w827072

def w018631 : Prop := w477406 → w237678

def w144148 : Prop := w477406 → w889040

def w795132 : Prop := w477406 → w489242

namespace w110877

open w113691

section Defs

def w308768 (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (w206035 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (w206035 (k := k) p.1) - X (w206035 (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (w227152 (N := N) i) - X (w206035 (k := k) a))

variable {L : Type} [Field L]

def w684805 {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def w694641 [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def w731304 {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = w652857 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.w107538 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def w220684 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), w339699 P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (w652857 E Y) (w023032 N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (w652857 E Y) (w308768 N k S) ≠ 0

def w414010 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), w339699 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), w731304 (w308768 N k S) P Q E Y I hM hn

def w907097 : Prop := w466723 → w220684 → w414010

def w170078 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), w339699 P → w731304 (w308768 N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.w000290 b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.w000290 b q (Y i - E a)

def w604203 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), w339699 P → w731304 F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.w965591 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def w719699 : Prop := w110414 → w220684 → w604203

def w619104 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), w339699 P → w731304 F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.w743066 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), w922406 P e →
            w021680 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.w548865 _⟩ = w652857 e x i

def w364863 : Prop := w870788 → w220684 → w619104

def w322127 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), w339699 P → w731304 (w308768 N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.w743066 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.w548865 _⟩ = w652857 e x i) →
        w757361 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.w372658 (fun i => φ ⟨Q.x i, U.w548865 i⟩) ≤ w694641 S e x

def w260209 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), w339699 P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), w922406 P e → w757361 e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → w021680 G e x ≠ 0 →
            ∑ i, w063121 (w684805 (S i) e (x i)) ≤
              w694641 S e x + ε * w063121 (w652857 e x) + err d C (log |(discr L : ℝ)|)

def w353997 : Prop :=
  w414010 → w170078 → w604203 → w658089 → w322127 →
    w619104 →
      (w818979 → w260209 w782069) ∧ (w477406 → w260209 w926082)

def w300586 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ w063121 (w684805 A e x)

def w743372 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, w063121 (w652857 e x) ≤ ∑ i, ht (x i) + C

def w310877 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), w757361 e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, w808530 (F i) (a i) (b i) ≠ 0) →
          w694641 S e (fun i => (a i : L) / b i) ≤
            log (w856042 (∏ i, b i * w808530 (F i) (a i) (b i)).natAbs) + C

def w735242 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def w260402 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (w816834 x : ℝ)

def w336372 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), w757361 e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, w808530 (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = w808530 f a b ∧
        w808530 (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = w808530 g a b

def w816059 : Prop :=
  w260209 w926082 → w300586 → w743372 → w310877 →
    w735242 → w260402 → w336372 → w449159

def w798797 : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    w856042 (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      w856042 (u * v).natAbs ≤ w856042 u.natAbs * w856042 v.natAbs ∧
      w856042 (u ^ 2).natAbs = w856042 u.natAbs ∧ w856042 u.natAbs ≤ u.natAbs

def w980300 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      w808530 f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (w816834 x : ℝ) ^ 2

def w418787 : Prop :=
  w449159 → w798797 → w980300 → w100513

def w760044 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (w639313 f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (w816834 (w612997 (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def w633098 : Prop :=
  w100513 → w760044 → w163120

def w356981 : Prop :=
  w449159 → w798797 → w980300 → w827072

def w205664 : Prop := w449159 → w798797 → w237678

def w179898 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, w668630 φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((w301736 φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (w301736 φ i - Polynomial.C α).natDegree = d ^ i

def w743771 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((w301736 φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def w541821 : Prop :=
  w449159 → w798797 → w179898 → w743771 → w889040

def w457657 : Prop := w449159 → w798797 → w489242

end w110877

end w387988
