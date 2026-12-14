module
public import P.M91011
public import P.M82356

@[expose] public section

noncomputable section

namespace w387988

open NumberField Height IsDedekindDomain Real Module MvPolynomial w351061

def w622199 {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def w282977 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (w622199 2 f).encard ≤ B

def w357825 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (w622199 2 f).encard ≤ B

def w561318 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (w622199 m f).encard ≤ B

def w123953 : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def w821534 : Prop := w818979 → w282977

def w025844 : Prop := w477406 → w357825

def w342487 : Prop := w818979 → w561318

def w083747 : Prop := w818979 → w123953

namespace w113691

section Defs

variable {L : Type} [Field L] [NumberField L]

def w063121 {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def w616154 {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def w277181 {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def w393548 {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def v034543 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  w063121 fun p : Fin N × Fin N => w393548 e x p.1 - w393548 e x p.2

def w757361 {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def w319818 {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def w162618 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : w319818 e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def w895859 {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ w319818 e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def w446755 {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (w277181 e x)}

def w022981 (x : L) : Fin 2 → L := ![x, 1]

def w447132 (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (w022981 '' S)

def w316604 {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => w439130.w759970.w546613 p q r (w022981 (e a))

def w122218 {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  w757361 e ∧ S ⊆ w446755 e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ w447132 S, ∀ q ∈ w447132 S, ∀ r ∈ w447132 S, w439130.w759970.w693082 ![p, q, r] →
      w616154 e ≤ w616154 (w316604 e p q r)

def v882743 {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def w652857 {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def w922406 {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def w339699 {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def w021680 {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def w782069 (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def w926082 (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def w298507 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), w122218 e S → S.Finite → S.encard ≤ B

def w897564 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), w122218 e S → S.Finite → S.encard ≤ B

def Frame : Prop := w298507 → w282977

def w086886 : Prop := w897564 → w357825

def w743146 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : w319818 e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def w166684 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : w319818 e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def w606860 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), w757361 e → (∀ a, x ≠ e a) →
    v034543 e x - log 2 ≤ w063121 (w393548 e x) - w743146 e x

def w365021 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    w757361 e → (∀ a, x ≠ e a) → IsSquare (w277181 e x) → w166684 e x ≤ 3 / 4 * v034543 e x

def v349236 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    w757361 e → (∀ a, x ≠ e a) → IsSquare (w277181 e x) →
      v034543 e x / 4 - log 2 ≤ w063121 (w393548 e x) - w162618 e x

def w035431 : Prop := w606860 → w365021 → v349236

def w896416 : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    w757361 e → w895859 e ≤ C * (w616154 e + 1)

def w194926 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    w757361 e → (∀ a, x ≠ e a) → ht x ≤ v034543 e x + C * (w616154 e + 1)

def w547427 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    w757361 e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    v034543 e p ≤ η * (w616154 e + 1) → v034543 e q ≤ η * (w616154 e + 1) →
    v034543 e r ≤ η * (w616154 e + 1) →
      w616154 (w316604 e (w022981 p) (w022981 q) (w022981 r)) ≤ C * η * (w616154 e + 1) + C

def v234420 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), w122218 e S →
      {x ∈ S | ¬ (c * (ht x + w616154 e + 1) ≤ v034543 e x ∧ T ≤ ht x + w616154 e + 1)}.encard ≤ B

def w933725 : Prop := w194926 → w547427 → w439130.w759970.v286976 → v234420

def w694618 : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = w277181 e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (w616154 e + 1 + ht (z i))

def w659881 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), w339699 P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        w922406 P e → w757361 e → (∀ i a, x i ≠ e a) → w021680 G e x ≠ 0 →
          ∑ i, w063121 (w393548 e (x i)) ≤
            v882743 e x + ε * w063121 (w652857 e x) + err d C (log |(discr L : ℝ)|)

def w206035 {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def w227152 {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def w023032 (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (w206035 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (w206035 (k := k) p.1) - X (w206035 (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (w227152 (N := N) q.1) - X (w206035 (k := k) q.2))

def w108752 {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = w652857 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.w107538 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (w023032 N k)

def w466723 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), w339699 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), w108752 P Q E Y I hM hn

def w202597 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), w339699 P → w108752 P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.w000290 b q (E a)) ∧ ∀ i a, Q.w000290 b q (Y i - E a)

def w110414 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), w339699 P → w108752 P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.w965591 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def w658089 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def w097573 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), w339699 P → w108752 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.w743066 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.w548865 _⟩ = w652857 e x i) →
        w757361 e → (∀ i a, x i ≠ e a) → Q.w372658 (fun i => φ ⟨Q.x i, U.w548865 i⟩) ≤ v882743 e x

def w870788 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), w339699 P → w108752 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.w743066 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), w922406 P e →
            w021680 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.w548865 _⟩ = w652857 e x i

def w072761 : Prop :=
  w466723 → w202597 → w110414 → w658089 → w097573 → w870788 →
    (w818979 → w659881 w782069) ∧ (w477406 → w659881 w926082)

def w069305 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), w063121 (fun i => (v i : L)) = w063121 v) ∧
      ∀ t : K, ht (t : L) = ht t

def w328587 : Prop := w439130.w759970.v647082 → w069305 → w694618

def w992121 : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → w339699 P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      w122218 e S → S.Finite → w922406 P e → S.encard ≤ B

def w680881 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    w339699 P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      w122218 e S → S.Finite → w922406 P e → S.encard ≤ B

def w838271 : Prop := w659881 w782069 → v349236 → w896416 → v234420 → w694618 → w069305 → w992121

def w585232 : Prop := w659881 w926082 → v349236 → w896416 → v234420 → w680881

def w241402 : Prop := (w992121 → w298507) ∧ (w680881 → w897564)

def w198344 : Prop :=
  Frame → w606860 → w365021 → w035431 → w896416 → w194926 → w547427 →
    w439130.w759970.v286976 → w933725 → w439130.w759970.v647082 → w328587 →
    w466723 → w202597 → w110414 → w658089 → w097573 → w870788 →
    w072761 → w069305 → w838271 → w241402 → w821534

def w066298 : Prop :=
  w086886 → w606860 → w365021 → w035431 → w896416 → w194926 → w547427 →
    w439130.w759970.v286976 → w933725 →
    w466723 → w202597 → w110414 → w658089 → w097573 → w870788 →
    w072761 → w585232 → w241402 → w025844

end w113691

end w387988
