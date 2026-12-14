module
public import P.M54363

@[expose] public section

namespace w387988.w304991

open w351061

def w709514 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → w160820 A B ≠ 0 →
    0 < (w884578 A B).1 ∧ 0 < (w884578 A B).2 ∧
    (w884578 A B).1.Coprime (w884578 A B).2 ∧
    ((w884578 A B).1 + (w884578 A B).2) * w753557 A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (w160820 A B).natAbs ∧
    (w884578 A B).1 * (w884578 A B).2 * ((w884578 A B).1 + (w884578 A B).2) *
      w753557 A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (w160820 A B).natAbs

def w032807 : Prop :=
  ∀ A B : ℤ, w102580 A B → A ≠ 0 → B ≠ 0 → w160820 A B ≠ 0 →
    w856042 ((w884578 A B).1 * (w884578 A B).2 * ((w884578 A B).1 + (w884578 A B).2)) *
        w753557 A B * w756046 A B ≤
      w452801 * w825106 A B * A.natAbs * B.natAbs

def w218979 : Prop := w709514 → w032807

def w322894 : Prop :=
  ∀ A B : ℤ, w102580 A B → A ≠ 0 → B ≠ 0 → w160820 A B ≠ 0 →
    (w856042 ((w884578 A B).1 * (w884578 A B).2 * ((w884578 A B).1 + (w884578 A B).2)) :
        ℝ) * w756046 A B ≤
      w452801 * w825106 A B * (((w884578 A B).1 + (w884578 A B).2 : ℕ) : ℝ) *
        (w326043 A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (w884578 A B).1 + (w884578 A B).2 ≤ 31 * w326043 A B

def w527781 : Prop := w709514 → w032807 → w322894

def w297733 (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (w856042 (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def w509498 : Prop := ∀ K : ℕ → ℕ, w043280 K → w297733 K

def w302460 : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, w102580 q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ w160820 q.1 q.2 ≠ 0 ∧
      w884578 q.1 q.2 = (a, b) ∧ w756046 q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def w302035 : Prop := w709514 → w302460

def w757139 : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ w843416 n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def w260090 (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w706682 X Z q.1 q.2 ∧ w756046 q.1 q.2 = s) →
    (S.card : ℝ) ≤
      w549015 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def w649782 : Prop :=
  w322894 → w302460 → w757139 → ∀ K C : ℕ → ℕ, w043280 K →
    w297733 K → w381151 C → w260090 K C

def w584200 : Prop :=
  w322894 → ∀ K C : ℕ → ℕ, w297733 K → w260090 K C →
    w711870 (w816018 K C)

def w563031 : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, w102580 q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ w160820 q.1 q.2 ≠ 0 ∧
      (w825106 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ w096023 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def w405310 : Prop := w757139 → w563031

def w844452 : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (w326043 q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def w695611 : Prop :=
  ∀ C : ℕ → ℕ, w711870 C → w563031 → w844452 → w828967 (w768112 C)

def w322635 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w444937 A B ≤ 6912 * w326043 A B

def w415974 : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, w711870 C₁ → w828967 C₂ → w322635 →
    w921248 (w868402 C₁ C₂)

def w447600 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (w816018 K C) ∧ Computable (w768112 (w816018 K C)) ∧
    Computable (w868402 (w816018 K C) (w768112 (w816018 K C))) ∧
    Computable (w733990 (w816018 K C))

end w387988.w304991
