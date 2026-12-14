import Mathlib
import R.M61719
import R.M88821
import R.M28136
import R.M21671
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w534766 (R : w364034.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : w129261 Y),
      w193475 R k Y p B → w193475 R k Y p B' → B.v472058 B' := by
  intro k hk w532320 Y p hft hqc w418967 B B' hB hB'
  obtain ⟨W, q, g, w776756, w388331, w601808, w611706, w553300, w884892, hcomp⟩ :=
    w656179 Y p
  have : AlgebraicGeometry.IsAffine W := w776756
  have : AlgebraicGeometry.IsReduced W := w388331
  have : AlgebraicGeometry.LocallyOfFiniteType q := w601808
  have : AlgebraicGeometry.QuasiCompact q := w611706
  have : AlgebraicGeometry.Etale g := w553300
  have : AlgebraicGeometry.Surjective g := w884892
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => w884892.surj y
  exact (hB W q g hcomp hs).v478784 (hB' W q g hcomp hs) (w129261.w151141 _)

end w947660

end
