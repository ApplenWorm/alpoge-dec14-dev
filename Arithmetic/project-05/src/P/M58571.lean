module
public import P.M48776

@[expose] public section

namespace w439130.w409989

open w351061 w387988

noncomputable def w553145 (n : ℕ) : ℕ := Nat.nth Squarefree n

noncomputable def w047639 (n : ℕ) : ℕ := w553145 (n + 1) - w553145 n

noncomputable def w932504 (A : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (Nat.count Squarefree (N + 1)), (w047639 n : ℝ) ^ A) / N

def w769405 (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with 2 ≤ m.factorization p, p ^ m.factorization p

def w723038 (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S with p.Prime, p ^ m.factorization p

def w467014 (p : ℕ) : ℕ := if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

end w439130.w409989
