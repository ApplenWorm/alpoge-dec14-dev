module
public import P.M23405
public import P.M05909

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

def w236745 (k κ C : ℕ) : ℕ := k + 4 * κ + C + 8

def w155053 (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ a b a' b' : ℕ, a ≤ b → a' ≤ b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N → a = a' ∧ b = b'

def w708169 : Prop :=
  ∀ N x y z : ℕ, 1 ≤ N → 0 < x → 0 < y → x ^ N + y ^ N = z ^ N →
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ X.Coprime Y ∧ X ^ N + Y ^ N = Z ^ N

def w311898 : Prop :=
  ∀ K : ℕ → ℕ, w320756 K → ∀ N X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X ^ N + Y ^ N = Z ^ N → K 0 + 7 ≤ N → False

def w213096 : Prop :=
  ∀ N a b a' b' : ℕ, 1 ≤ N → 0 < a → 0 < b → 0 < a' → 0 < b' →
    a ^ N + b ^ N = a' ^ N + b' ^ N →
    ∃ g A B A' B' : ℕ, 0 < g ∧ a = g * A ∧ b = g * B ∧ a' = g * A' ∧ b' = g * B' ∧
      (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) ∧ A ^ N + B ^ N = A' ^ N + B' ^ N

def w002355 : Prop :=
  ∀ N A B A' B' : ℕ, 1 ≤ N → 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' → A ≠ B' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    w820413 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N]

def w789812 : Prop :=
  ∀ N A B A' B' : ℕ, (∀ d : ℕ, d ∣ A → d ∣ B → d ∣ A' → d ∣ B' → d = 1) →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1

def w316034 : Prop :=
  ∀ κ C : ℕ, w729694 4 κ C → ∀ N A B A' B' : ℕ, 0 < A → 0 < B → 0 < A' → 0 < B' → A ≠ A' →
    A ^ N + B ^ N = A' ^ N + B' ^ N →
    Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1 →
    w820413 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] →
    4 * κ + C + 1 ≤ N → False

def w376775 : Prop :=
  w708169 → w311898 → w213096 → w002355 →
    w789812 → w316034 →
    ∀ (K : ℕ → ℕ) (κ C : ℕ), w320756 K → w729694 4 κ C →
      w155053 (w236745 (K 0) κ C)

def w701483 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ => w236745 p.1 p.2.1 p.2.2

end w439130.w409989.w451509
