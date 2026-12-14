module
public import P.M06487

@[expose] public section

namespace w387988

def w882629 (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def w103775 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, w882629 M x u ∧ u 0 = y

def w644823 : Prop := w345383 → w103775

def w087097 : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, w882629 M (x + y) u ∧
    w882629 M x v ∧ w882629 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def w885754 : Prop := w345383 → w087097

def w160530 : Prop := w103775 → w087097

end w387988
