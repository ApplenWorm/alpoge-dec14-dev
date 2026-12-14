import P.M10391

section

namespace w403962.w926509
open w439130 w439130.v447140

def w909624 (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def w885794 (n d t : ℕ) : ℕ := w909624 (2 * (n - 1)) (w886195 n d t) + w356611 n d t + 4 * n

def w002529 (n d t : ℕ) : ℕ := 6 * w885794 n d t + w886195 n d t + 8 * (d + 2)

def w716925 (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  w836684 (w283155 (B (w002529 n d t)) (B (w002529 n d t)) (w002529 n d t)) d

def w799813 (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, w053542 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      w428036 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end w403962.w926509
