import Mathlib
import R.M08729
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w368123 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
    (q : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c))),
    AlgebraicGeometry.Smooth q ∧
      q ≫ w643991 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
      w360251 t.ker U = (w774289 k c Finset.univ).comap q

theorem w597691 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (s : Y ⟶ Spec (CommRingCat.of k)) (t : X ⟶ Y) (c : ℕ) :
    w368123 s t c ↔
      ∀ x : X, ∃ (U : Y.Opens) (_ : t.base x ∈ U)
        (q : U.toScheme ⟶ w776099 k (ULift.{u} (Fin c))),
        AlgebraicGeometry.Smooth q ∧
          q ≫ w643991 k (ULift.{u} (Fin c)) = U.ι ≫ s ∧
          w360251 t.ker U = (w774289 k c Finset.univ).comap q :=
  Iff.rfl

end w947660

end
