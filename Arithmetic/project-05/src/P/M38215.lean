import P.M99338
import P.M15162

namespace w630365

namespace w743285

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def v915932 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def w947263 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  v915932 ρ y ∧ ∀ p ∈ S, aeval y p = 0

def w122875 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, w947263 ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, w947263 ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, w947263 ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, w947263 ρ S y → aeval y q = 0

end w743285

end w630365
