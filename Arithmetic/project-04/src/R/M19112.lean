import Mathlib
import R.M40120
import R.M09965
import R.M97060
import R.M97966
import R.M78106
import R.M26590
import R.M29553
import R.M88987
import R.M49967
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w739343 (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem w031858 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : w389887 X)
    (hd : d.w817765 p I m E) (hI : ∀ x : ↥X, w900427 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), w900427 (d.w152738 I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [w389887.v161519]
        infer_instance
      · intro x
        rw [w389887.w987355, w602465]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨w260088, w265350⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := w260088
      have hπ : w718279 (d.map s) (d.center s) := d.w422292 s hs'
      have w937731 : w537593 (d.proj s ≫ p) (d.center s) (d.w512112 E s) := hd.w164846 s hs'
      have w808078 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [w389887.w375097, Category.assoc]
        exact w335140 w937731 hπ
      refine ⟨w808078, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := w808078
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        w739343 k (d.proj (s + 1) ≫ p)
      have w525960 : d.w152738 I m s ≤ (d.center s) ^ m :=
        w545916 (d.proj s ≫ p) (d.center s) (d.w152738 I m s) (d.w512112 E s)
          w937731 m (hd.w425098 s hs')
      have w214820 : d.w152738 I m (s + 1)
          = w419789 (d.map s) (d.center s) (d.w152738 I m s) m hπ w525960 :=
        w088102 (d.map s) (d.center s) (d.w152738 I m s) m hπ w525960
          (d.w152738 I m (s + 1)) (d.w212573 I m s (hd.w133838 s hs'))
      intro x
      rw [w214820]
      exact w476453 k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.w512112 E s) w937731 hπ (d.w152738 I m s) m w525960 w265350 x

theorem w122213 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : w389887 X)
    (hd : d.w817765 p I m E) (hI : ∀ x : ↥X, w900427 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    w900427 (d.w152738 I m t) x ≤ (m : ℕ∞) :=
  (w031858 k p I m E d hd hI t ht).2 x

end w947660
