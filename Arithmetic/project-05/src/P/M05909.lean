module
public import P.M91011
public import P.M48776

@[expose] public section

namespace w387988

open w351061 MvPolynomial

def w820413 {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def w729694 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → w820413 a →
    ∀ i, |(a i : ℝ)| ≤ C * (w856042 (∏ j, a j).natAbs : ℝ) ^ κ

def w872632 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, w729694 n κ C

def w924698 : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def w547162 : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def w603632 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def w180674 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ w820413 ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def w499188 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, w223414 (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def w743837 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ w729694 4 κ C

def w748443 : Prop := w477406 → w872632

def w012713 : Prop := w872632 → w924698

def w760241 : Prop := w872632 → w547162

def w796916 : Prop := w743837 → w180674

def w722588 : Prop := w586998 → w499188

def w544608 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → w729694 n κ C → w729694 n κ' C

def w935270 : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def w284927 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → w820413 (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def w494085 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → w935270 → w729694 n κ C → w284927 n κ C

def w737474 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      w820413 (fun i => c i * x i ^ N)}.Finite

def w064429 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → w284927 n κ C → w737474 n κ

def w341003 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def w997581 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    w820413 a → n = 2

def w353575 : Prop :=
  w494085 → w935270 → w544608 → w341003 → w997581 →
    w012713

def w666742 : Prop :=
  w494085 → w935270 → w544608 → w064429 → w796916

def w040933 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def w406351 : Prop :=
  w494085 → w935270 → w544608 → w341003 → w040933 →
    w872632 → w603632

def w441895 : Prop := w603632 → w547162

def w064282 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → w223414 k m → (w856042 m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def w118146 : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), w856042 (∏ i, u i).natAbs ≤ ∏ i, w856042 (u i).natAbs

def w607337 : Prop :=
  w064282 → w118146 → w722588

end w387988
