module
public import P.M49717
public import P.M16620

@[expose] public section

namespace w387988.w703637

open Polynomial Finset

def w214784 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def w429284 (d H b : ℕ) : ℕ := w214784 d H + 18 * (d + 1) * (b + 1)

def w363746 (H : ℕ) : ℕ := 2 * H + 3

def w998556 (a : ℕ) : ℕ := 4 * (a + 1)

def w080018 (a b : ℕ) : ℕ := 12 * (w998556 a + 1) * (b + 1)

noncomputable def w288471 (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def w055550 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def w502540 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  w055550 d H J (w363746 H) * 2 ^ (J * d) *
      K (J * d) (w055550 d H J (w363746 H)) 0 +
    w055550 d H J (w363746 H)

def w457306 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (w998556 a * w363746 H + d * w080018 a b) + w429284 d H b

def w186176 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  w457306 d H a b ^ (a + 1) + w080018 a b * w363746 H +
    9 * w502540 K d H (w080018 a b) * w429284 d H b ^ (4 * a + 5) + 1

def w537312 (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  w186176 K d H a b + (3 * (b + 1) * 4 ^ (k * w429284 d H b)) ^ (a + 1)

def w493095 (d H : ℕ) : ℕ := w214784 d H + 2 * d + 2

noncomputable def w057405 (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * w493095 d H))

def w146181 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  w537312 K d H k 0 (4 * 4 ^ (k * w493095 d H))

def w912480 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  w537312 K 1 1 2 a b

end w387988.w703637
