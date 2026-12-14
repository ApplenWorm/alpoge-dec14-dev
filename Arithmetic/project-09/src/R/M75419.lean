import Mathlib
import R.M20593
import R.M25636

open CategoryTheory AlgebraicGeometry

namespace w947660

universe u

variable {R : Type u} [CommRing R]

private theorem w179451 (I : Ideal R) (x : ↥(w329218 I 0)) :
    algebraMap ↥(w329218 I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem w995697 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(w329218 I 0) ↥(reesAlgebra I) (w538680 I r) := by
  apply Subtype.ext
  rw [w179451, w346961]
  rfl

private noncomputable def w418056 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(w329218 I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [w995697]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(w329218 I 0) s) _

private theorem w013665 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ w418056 I s) :
    x ∈ Algebra.adjoin ↥(w329218 I 0) s := hx

private theorem w389331 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(w329218 I 0) s) :
    x ∈ w418056 I s := hx

private theorem w325625 (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ w418056 I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact w389331 I s y (Algebra.subset_adjoin hy)

private theorem w441934 (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(w329218 I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact w013665 I s x (w325625 I s hx)

theorem w913607 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(w329218 I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, w441934 I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance w101882 (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(w329218 I 0) ↥(reesAlgebra I) :=
  w913607 I

private theorem w204927 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem w124489 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (w269420.w198080 I) := by
  have hft : Algebra.FiniteType ↥(w329218 I 0) ↥(reesAlgebra I) :=
    w913607 I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (w329218 I)) :=
    inferInstance
  rw [w269420.w356529]
  exact w204927 _ _ h1 (isIso_SpecMap_iff.mpr (w538680 I).bijective)

instance w422225 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (w269420.w198080 I) :=
  w124489 I

theorem w054651 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (w269420.w198080 I) := by
  have := w124489 I
  infer_instance

instance w719121 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (w269420.w198080 I) :=
  w054651 I

theorem w324881 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (w269420.w198080 I) := by
  have := w124489 I
  infer_instance

instance w992478 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (w269420.w198080 I) :=
  w324881 I

theorem w497991 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (w269420.w198080 I) := by
  have := w124489 I
  infer_instance

instance w380552 (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (w269420.w198080 I) :=
  w497991 I

end w947660
