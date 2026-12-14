import Mathlib
import R.M29553
import R.M91027
import R.M62713
import R.M97270
import R.M01718
import R.M29989
import R.M01475
import R.M04054
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w266125

theorem w707279
    (hinv : w863653.{u}) (P Q : ℕ → Prop) (A : ℕ → w015599.{u})
    (L L' : w015599.{u})
    (w644076 : ∀ a b : ℕ, a < b → P b → Q a)
    (w800715 : w715467 Q L L')
    (w157548 : ∀ j : ℕ, w883508 P j (A j) L)
    (w254445 : w309387 hinv P A)
    (w262368 : w846678 hinv P A L) :
    w398405 P (w871997 hinv A) L := by
  refine
    { cert := ?_, base_change := ?_, w921036 := ?_, pushforward := ?_,
      order_le := ?_, center_nonempty := ?_, w127779 := ?_, w903435 := ?_,
      w534293 := ?_, w695761 := ?_ }
  · intro T w573381 hdim hO i hi
    exact w010711 hinv P A L w254445 w262368 T w573381 hdim
      ((w933046.w078772 T).mp hO) i hi
  · intro T w573381 hdim hO K _ _ f E' w550553 hV' hP' w494166
    have w955860 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
        w900427 ((T.v288993 K f).w430183 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (w933046.w078772 ((T.v288993 K f).w430183 E')).mp w494166 x
      rwa [w933046.w754767, w933046.w445371] at h
    exact w262368.base_change T w573381 hdim ((w933046.w078772 T).mp hO) K f E' w550553 hV'
      hP' w955860
  · intro T w573381 hdim hO K _ _ f E' w550553 hV' hP' w494166
    have w955860 : ∀ x : ↥((T.v288993 K f).w430183 E').scheme,
        w900427 ((T.v288993 K f).w430183 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (w933046.w078772 ((T.v288993 K f).w430183 E')).mp w494166 x
      rwa [w933046.w754767, w933046.w445371] at h
    exact w262368.w921036 T w573381 hdim ((w933046.w078772 T).mp hO) K f E' w550553
      hV' hP' w955860
  · intro T w573381 hdim hO w340201 w098827 Y q e _ hq w387345 J w353089 w485398 hJi
    exact w316615 hinv P Q A L L' w254445 w262368 w157548 w800715 w644076 T w573381 hdim hO
      w340201 w098827 Y q e hq w387345 J w353089 w485398 hJi
  · intro T w573381 hdim hO i hi x
    exact w022528 hinv P A L w262368 T w573381 hdim ((w933046.w078772 T).mp hO) i hi x
  · intro T w573381 hdim hO i hi
    exact w722403 hinv P A L w254445 w262368 T w573381 hdim
      ((w933046.w078772 T).mp hO) i hi
  · intro T w573381 hdim hO
    exact w185466 hinv P A L w254445 w262368 T w573381 hdim
      ((w933046.w078772 T).mp hO)
  · intro T w573381 hdim hO Y q g _ hq E' w550553 hV' hP' w494166
    have w098827 : ((T.w140027 Y q g).w430183 E').mult = T.mult :=
      (w933046.w754767 (T.w140027 Y q g) E').trans
        (T.w805875 Y q g)
    have w955860 : ∀ x : ↥((T.w140027 Y q g).w430183 E').scheme,
        w900427 ((T.w140027 Y q g).w430183 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (w933046.w078772 ((T.w140027 Y q g).w430183 E')).mp w494166 x
      rwa [w098827] at h
    exact w262368.w903435 T w573381 hdim ((w933046.w078772 T).mp hO) Y q g hq E' w550553
      hV' hP' w955860
  · intro T w573381 hdim hO Y q g _ _ hq E' w550553 hV' hP' w494166
    have w098827 : ((T.w140027 Y q g).w430183 E').mult = T.mult :=
      (w933046.w754767 (T.w140027 Y q g) E').trans
        (T.w805875 Y q g)
    have w955860 : ∀ x : ↥((T.w140027 Y q g).w430183 E').scheme,
        w900427 ((T.w140027 Y q g).w430183 E').ideal x ≤ (T.mult : ℕ∞) := by
      intro x
      have h := (w933046.w078772 ((T.w140027 Y q g).w430183 E')).mp w494166 x
      rwa [w098827] at h
    exact w262368.w534293 T w573381 hdim ((w933046.w078772 T).mp hO) Y q g hq
      E' w550553 hV' hP' w955860
  · intro T w573381 hdim hO hemp
    exact w816527 hinv P A T w573381 hdim
      ((w933046.w078772 T).mp hO) hemp

theorem w835288
    (hinv : w863653.{u}) (n : ℕ) (A : ℕ → w015599.{u})
    (L L' : w015599.{u})
    (w800715 : w715467 (fun d => d < n) L L')
    (w157548 : ∀ j : ℕ, w883508 (fun d => d ≤ n) j (A j) L)
    (w254445 : w309387 hinv (fun d => d ≤ n) A)
    (w262368 : w846678 hinv (fun d => d ≤ n) A L) :
    w398405 (fun d => d ≤ n) (w871997 hinv A) L :=
  w707279 hinv (fun d => d ≤ n) (fun d => d < n) A L L'
    (fun _ _ hab hb => lt_of_lt_of_le hab hb) w800715 w157548 w254445 w262368

end w266125

end w947660
