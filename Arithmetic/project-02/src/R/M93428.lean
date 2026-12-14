import Mathlib
import R.M73645
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w668371 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    w914489 p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := w313078 p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem w215506 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    w059955 p ([] : List X.IdealSheafData) := by
  rw [w992416]
  refine ⟨?_, fun x => w668371 p x⟩
  intro D hD
  simp at hD

end w947660
