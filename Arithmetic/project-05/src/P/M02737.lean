module
public import P.M59235

@[expose] public section

namespace w387988

def w302087 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def w103685 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, w882629 M x u ∧ u 0 = y

def w445058 (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, w882629 M (x + y) u ∧
    w882629 M x v ∧ w882629 M y w ∧ u 0 = v 0 + w 0 + 2 * z

def w546774 : Prop :=
  ∀ M₁ : ℕ, w302087 M₁ → w103685 (max M₁ 2)

def w005973 : Prop :=
  ∀ M₁ : ℕ, w302087 M₁ → w445058 (max M₁ 2)

def w045040 : Prop :=
  ∀ M₀ : ℕ, w103685 M₀ → w445058 M₀

end w387988
