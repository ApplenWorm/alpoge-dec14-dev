import Mathlib
import R.M62918
import R.M65300

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

def w269286 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem w594767 : w269286.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ w713276
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact w713276
    (w906479 X
      (fun y => w120702 p y) h₁ h₂ hx₁ hx₂)

end w947660
