module
public import P.M75014

@[expose] public section

namespace w387988.w902596
open w351061

def w379068 (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def w334092 (K d M : ℕ) : ℕ :=
  w379068 d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * w379068 d M ^ 9) ^ d)

def w198190 (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def w330933 (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def w779714 (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def w678352 (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def w436170 (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def w629231 (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, w330933 (e + 2) (w334092 (K (2 * e + 3)) (e + 2))) ∧
    w779714 (84 + 24 * Nat.log 2 (K 23)) ∧
    w678352 (80 + 8 * Nat.log 2 (K 5)) ∧
    w436170 (w198190 (K 1))

def w887841 : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def w657075 : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (w379068 (e + 2) M : ℤ) * |x| ^ e

def w596497 : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def w556820 : Prop :=
  w887841 → w657075 → w596497 → ∀ e K : ℕ,
    w153163 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      w330933 (e + 2) (w334092 K (e + 2))

def w988821 : Prop :=
  ∀ K : ℕ, w742367 (1 / (((23 : ℕ) : ℝ) + 1)) K → w779714 (84 + 24 * Nat.log 2 K)

def w094369 : Prop :=
  ∀ K : ℕ, w432191 (1 / (((5 : ℕ) : ℝ) + 1)) K → w678352 (80 + 8 * Nat.log 2 K)

def w537910 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def w131677 : Prop :=
  w537910 → ∀ K : ℕ, w919875 (1 / (((1 : ℕ) : ℝ) + 1)) K →
    w436170 (w198190 K)

theorem w456848 (hG : w887841) (hD : w657075) (hV : w596497)
    (hF : w556820) (hW : w988821) (w252588 : w094369)
    (hτ : w537910) (hL : w131677) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)) : w629231 K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : w170786 (1 / ((n : ℝ) + 1)) (K n) :=
    w186404 w371999 _ _ (hpos n) (hK n)
  have w313712 (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (w704849 w371999 w713496 _ _ (hpos _) (hcf _)),
    hW _ (w123756 w371999 w447365 _ _ (hpos _) (w313712 _) (hK _)),
    w252588 _ (w335481 w371999 w540019 _ _ (hpos _) (hcf _)),
    hL hτ _ (w749156 w371999 _ _ (hpos _) (hcf _))⟩

end w387988.w902596
