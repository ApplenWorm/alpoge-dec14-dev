import Mathlib
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w626325 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : w624375 p U m)
    (S : Finset (Fin m)), S.card = c ∧ w360251 τ.ker U = ch.w230504 S

theorem w905564 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) :
    w626325 p τ c ↔
      ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (m : ℕ) (ch : w624375 p U m)
        (S : Finset (Fin m)), S.card = c ∧ w360251 τ.ker U = ch.w230504 S :=
  Iff.rfl

end w947660
