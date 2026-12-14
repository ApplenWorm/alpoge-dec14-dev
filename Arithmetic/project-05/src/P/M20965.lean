module
public import P.M23405
public import P.M29757

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

def w744005 (K : ℕ → ℕ) : ℕ := (K 9 + 1) ^ 14

def w071449 (B : ℕ) : Prop :=
  ∀ n m : ℕ, w958142 n → w223414 3 m → (m = n + 1 ∨ n = m + 1) → n ≤ B

def w046394 : Prop :=
  ∀ K : ℕ, w052222 (1 / 10) K → w071449 ((K + 1) ^ 14)

end w439130.w409989.w451509
