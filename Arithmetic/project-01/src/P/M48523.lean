import P.M65233

namespace w595962

open w807688 NumberField CategoryTheory

def w926949 {K : w870640} (A B : w589644 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : w207321 A →+ w207321 B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def w574526 (g d n N : ℕ) : Prop := ∀ (K : w870640) [NumberField K] (A : Fin (N + 1) → w589644 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : w793557 K) (E : v200799 w), n < E.p → w966096 (A i) w) → ∃ a b, a ≠ b ∧ w926949 (A a) (A b)

def w195256 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, w574526 g n n (B n)

def w827521 : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, w574526 g d n (B n)

end w595962
