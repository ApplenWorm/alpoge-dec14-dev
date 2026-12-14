module
public import P.M88652

@[expose] public section

namespace w439130.w409989.w451509

def w218176 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def w898079 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  w218176 T k (Nat.factorial (k + 1)) j + 1

def w756011 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def w566258 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  w756011 (w898079 T) k j

def w759905 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def w599756 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := w759905 (w218176 T) d H j

end w439130.w409989.w451509
