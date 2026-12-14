import Mathlib
import R.M91027
import R.M56247
import R.M32825
import R.M59391
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w064297 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem w774502 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem w556172 :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem w230319 :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem w084829 :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z w512847
  have w713276 : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact w512847 ((Scheme.IdealSheafData.w241542 Z).mpr he)
  obtain ⟨x, hx⟩ := w713276
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.w618865 _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem w254129 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (w164210 T K f) := by
  intro T K _ f
  have w947021 : AlgebraicGeometry.Flat (w719513 T.base K f) := w646006 ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.w011900 (w719513 T.base K f)).flip)
    w947021

theorem w007133 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (w164210 T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (w719513 T.base K f) :=
    w489979 ..
  exact w793215 T.w011900
    (CategoryTheory.Limits.pullback.snd T.w011900 (w719513 T.base K f))
    (w719513 T.base K f) (w164210 T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.w011900 (w719513 T.base K f)).flip

theorem w861453 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (w164210 T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (w164210 T K f) :=
    w007133 T K f
  exact w084829 _ _ (w164210 T K f) I hI

end w947660
