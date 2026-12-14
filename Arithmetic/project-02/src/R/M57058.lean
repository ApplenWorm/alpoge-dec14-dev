import Mathlib
import R.M27649
import R.M78189

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w001512 (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : w129261 X) : Prop :=
  AlgebraicGeometry.Smooth (s.v387898 ≫ f) ∧
  AlgebraicGeometry.IsProper s.v387898 ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.v387898 f.smoothLocus) ∧
  Dense (s.v387898.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.w602982 ((w541461 f : TopologicalSpace.Closeds X) : Set X) ∧
  w628910 (w186931 s.v387898 (w541461 f))

theorem w838726 (R : w748736.{u}) :
    w530566 R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        w001512 k X f (R k X f) :=
  Iff.rfl

end w947660

end
