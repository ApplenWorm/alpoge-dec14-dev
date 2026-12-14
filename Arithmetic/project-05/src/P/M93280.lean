module
public import P.M23405
public import P.M34985

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

def w875030 (K : ℕ → ℕ) (j : ℕ) : ℕ := 16 * K (5 * j + 4) ^ 4 * (10 * j + 11)

def w925273 (K : ℕ → ℕ) : ℕ := (5 * K 9) ^ 4

def w670901 (C : ℕ → ℕ) : Prop :=
  ∀ j x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℝ) ≤
      (C j : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def w243711 (B : ℕ) : Prop := ∀ n : ℕ, w223414 3 n → w223414 3 (n + 2) → n ≤ B

def w828517 : Prop :=
  w752572 → w168232 → w771197 →
    ∀ j K x : ℕ, w481361 (1 / (5 * ((j : ℝ) + 1))) K → 1 ≤ x →
      ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℝ) ≤
        ((16 * K ^ 4 * (10 * j + 11) : ℕ) : ℝ) * (x : ℝ) ^ (1 / ((j : ℝ) + 1))

def w030134 : Prop :=
  ∀ K : ℕ, w052222 (1 / 10) K → w243711 ((5 * K) ^ 4)

def w224257 : Prop :=
  ∀ K : ℕ → ℕ, Computable K → Computable (w875030 K)

end w439130.w409989.w451509
