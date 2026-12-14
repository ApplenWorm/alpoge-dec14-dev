module
public import P.M95130

@[expose] public section

namespace w387988

def w674551 (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def w122886 (n d k : ℕ) : ℕ := n + (k - 1) * d

def w572863 (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ w674551 n d k = y ^ l

def w954506 (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end w387988
