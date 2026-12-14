import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace w947660

variable {X : Scheme.{u}}

def w872467 (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure w879862 (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  w555017 : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : w872467 E M
  w716046 : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end w947660
