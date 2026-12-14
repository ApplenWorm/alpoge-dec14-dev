import Mathlib.Data.Nat.Factorial.Basic
section

namespace w403962.w560503

def w426207 (d : ℕ) : ℕ := 2 * d * (d + 1)

def w326984 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def w029046 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def w004418 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def w112560 (d : ℕ) : ℕ := 2 * d + 2

def w412438 (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

end w403962.w560503
