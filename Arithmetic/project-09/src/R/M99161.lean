import Mathlib
import R.M27865
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w541013

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : w129261 X}

theorem w060056 (d : w541013 k f s) (j : d.cover.I₀) :
    d.w174448 j ≫ (s.v387898 ≫ f) = (d.seq j).v387898 ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.w159663 j, Category.assoc]

private theorem w154844 {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem w262328 {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem w641440 (d : w541013 k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.w174448 j ≫ (s.v387898 ≫ f)) := by
  rw [d.w060056 j]
  exact (d.w246929 j).1

private theorem w966938 (d : w541013 k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.w174448 j)
      ≫ (s.v387898 ≫ f)).appTop.hom) := by
  have h := w154844 (d.w174448 j ≫ (s.v387898 ≫ f))
    ((d.seq j).top.affineCover) (w641440 d j) a
  rw [Category.assoc]
  exact h

theorem w950721 (d : w541013 k f s) :
    AlgebraicGeometry.Smooth (s.v387898 ≫ f) := by
  have w776756 : ∀ i : (d.w374024.bind fun j => (d.w374024.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.w374024.bind fun j => (d.w374024.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.w374024.X j).affineCover).X a))
  refine w262328 (s.v387898 ≫ f)
    (d.w374024.bind fun j => (d.w374024.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact w966938 d j a

end w541013

end w947660

end
