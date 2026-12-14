module
public import P.M70680

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField IsDedekindDomain Module Real w351061
open w387988.w113691 w387988.w295499

def w142955 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (v629579 a b c z) + 4 * (1 + ht a + ht b + ht c)

def w675080 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (v629579 a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        v629579 (v629579 a b c a') (v629579 a b c b') (v629579 a b c c') (v629579 a b c z) =
          v629579 a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → w661919 σ S → w661919 σ (v629579 a b c '' (S \ {c}))) ∧
      ∀ B, w895957 σ S B → w895957 σ (v629579 a b c '' (S \ {c})) B

def w601318 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def w962444 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def w425028 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def w990356 : Prop := w601318 → w962444 → w425028

def w472160 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def w696490 : Prop := w601318 → w472160

def w532846 (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def w743755 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ w532846 j

def w422013 : Prop := w601318 → w743755

def w902169 (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, w757361 e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, w063121 (w393548 e (x i)) ≤ v882743 e x +
          1 / ((t : ℝ) + 1) * w063121 (w652857 e x) + (log |(discr L : ℝ)| / d + C)

def w409372 : Prop :=
  w659881 w782069 → ∀ N k d t : ℕ, ∃ n C : ℕ, w902169 N k d t n C

def w901139 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    w757361 e → w757361 e' → (∀ i a, x i ≠ e a) →
      v882743 e x ≤ w895859 e + w895859 e' +
          ∑ i, (w063121 (w393548 e (x i)) - w481695 e e' (x i)) ∧
        w063121 (w652857 e x) ≤ w616154 e + ∑ i, ht (x i)

def w484659 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), w757361 e →
    w895859 e ≤ (4 * N + 2) * w616154 e + 2 * N ^ 2

def w891021 (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    w757361 e → w757361 e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      w481695 e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + w616154 e + w616154 e' + log |(discr K : ℝ)|) + C

def w784505 : Prop :=
  w901139 → w484659 → ∀ M d t n C : ℕ,
    w902169 M ((4 * M + 3) * (t + 1)) d t n C →
      w891021 M d t (n + M) (4 * M ^ 2 + C)

def w133848 (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → w661919 σ S → w895957 σ S B → w757361 e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (v629579 (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def w046979 : Prop :=
  w425028 → w486105 → w020434 → w472160 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → w891021 (m ^ 2) 2 t R C →
      w133848 B (m ^ 2) (2 * m) R (C + 10)

def w391739 (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    w661919 σ S → w895957 σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ v629579 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def w666636 (M R C : ℕ) : ℕ := R + M ^ 4 + w532846 (138 * C + 136) + M + 3

def w955678 : Prop :=
  w142955 → w675080 → w743755 → ∀ B M n R C : ℕ,
    w133848 B M n R C → w391739 B n (w666636 M R C)

end w387988.w623502
