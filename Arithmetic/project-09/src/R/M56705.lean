import Mathlib
import R.M61719
import R.M08729
import R.M59985
import R.M21731

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w537749 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : w716446 k Y p) where
  w640955 : ℕ
  dim : ℕ
  toAffine : G.w210473 ⟶ w776099 k (ULift.{u} (Fin dim))
  w302978 : 1 ≤ w640955
  w943592 : 1 ≤ dim
  w471345 : AlgebraicGeometry.IsClosedImmersion toAffine
  w672433 : toAffine ≫ w643991 k (ULift.{u} (Fin dim)) = G.w398194
  w258245 :
    w368123 (w643991 k (ULift.{u} (Fin dim))) toAffine w640955

namespace w537749

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : w716446 k Y p}

instance w771528 (P : w537749 G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.w471345

end w537749

def w874185.w991394 (R : w874185.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : w716446 k Y p),
    w537749 D → w537749 D' →
    (R k Y p D).v472058 (R k Y p D')

end w947660

end
