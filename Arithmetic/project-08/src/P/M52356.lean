module
public import P.M61491
public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Polynomial
open w387988.w897473 w387988.w295499

def w627488 : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, w027929 G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def w546981 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ w027929 G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def w947245 : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → w027929 Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → w027929 G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def w634232 : Prop := w627488 → w947245

def w357445 (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    w661919 σ S → w895957 σ S B → S.encard ≤ N

def w799614 : Prop :=
  w675080 → w627488 → w546981 → w947245 → ∀ B n N N' : ℕ, w391739 B n N →
    w390786 n 2 N' → w357445 B (N + 2 * n * (B + N') + 1)

def w254601 (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (w622199 2 f).encard ≤ B

def w796233 (B : ℕ) : Prop :=
  ∀ S : Set ℂ, w209991 S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def w774865 : Prop := ∀ B : ℕ, w254601 B → w796233 B

def w248332 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, w209991 S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def w685460 : Prop := ∀ B : ℕ, w796233 B → w248332 (B + 1)

def w847585 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, w209991 S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def w520551 : Prop := ∀ B : ℕ, w248332 B → w847585 (B + 1)

def w790145 : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def w539104 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def w479453 (N : ℕ) : Prop :=
  ∀ S : Set ℂ, w209991 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def w350973 : Prop :=
  w545559 → w964185 → w539104 → w790145 → ∀ B N : ℕ,
    w357445 B N → w847585 B → w479453 (B + N + 1)

def w911438 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def w969898 : Prop := ∀ N : ℕ, w479453 N → w911438 N

def w457166 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def w370677 : Prop :=
  ∀ N : ℕ, w911438 N → w457166 (N + 7)

end w387988.w623502
