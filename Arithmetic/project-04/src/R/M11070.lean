import Mathlib
import R.M98547
import R.M09965
import R.M97060
import R.M97966
import R.M78106
import R.M29553
import R.M07460
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w192199 (T : w933046.{u}) (hT : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) (s : T.v623521) :
    ∀ (i : ℕ), i ≤ s.tow129261.length →
      ∀ x : ↥(s.tow129261.v482225 i), w900427 (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.tow129261.isoZero.hom := inferInstance
      rw [s.w263128, w602465]
      exact w472461 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.tow129261.length := hn
      have w680186 := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 (n + 1)) :=
        w570236.w052950 w653086 hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.tow129261.v482225 (n + 1)) := inferInstance
      have w387345 : AlgebraicGeometry.Smooth (s.w468724 n) :=
        w570236.w440928 w653086 hT s n (le_of_lt hn')
      have w937731 : w537593 (s.w468724 n) (s.tow129261.center n) (s.boundary n) := by
        rw [w570236.w636240]
        exact s.w164846 n hn'
      have hle : s.ideal n ≤ s.tow129261.center n ^ T.mult :=
        w545916 (s.w468724 n) (s.tow129261.center n) (s.ideal n)
          (s.boundary n) w937731 T.mult (s.w425098 n hn')
      have heq : s.ideal (n + 1) =
          w419789 (s.tow129261.w058096 n) (s.tow129261.center n)
            (s.ideal n) T.mult (s.tow129261.w836267 n hn') hle :=
        w088102 (s.tow129261.w058096 n) (s.tow129261.center n)
          (s.ideal n) T.mult (s.tow129261.w836267 n hn') hle
          (s.ideal (n + 1)) (s.w723795 n hn')
      rw [heq]
      exact w476453 T.base (s.w468724 n)
        (s.tow129261.w058096 n) (s.tow129261.center n) (s.boundary n) w937731
        (s.tow129261.w836267 n hn') (s.ideal n) T.mult hle w680186 x

end w947660
