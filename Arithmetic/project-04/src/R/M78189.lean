import Mathlib
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace w947660

def w397227 (R : w748736.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → w543961 φ (R k X' f') (R k X f)

def w120865 : Prop :=
  ∃ R : w748736.{u},
    w530566 R ∧ w397227 R ∧ w857401 R

theorem w902289
    {R : w748736.{u}} (h : w397227 R) :
    w953847 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem w413129
    (h : w120865.{u}) :
    w193201.{u} := by
  obtain ⟨R, hres, w387345, w291879⟩ := h
  exact ⟨R, hres, w902289 w387345, w291879⟩

end w947660

end
