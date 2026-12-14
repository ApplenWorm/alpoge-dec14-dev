import Mathlib
import R.M29553
import R.M91027
import R.M28420
import R.M77298
import R.M16430
import R.M81686
import R.M49351
import R.M17238
import R.M23214
import R.M29989
import R.M96559
import R.M47130
import R.M62695
import R.M04737
import R.M51299
import R.M44925
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w535969

theorem w512193
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (w865836 : w015599.{u})
    (hspec : ∀ i : ℕ, w883508 P i (A i) w865836)
    (hshift : w516871 P A)
    (w254445 : w309387.{u}) (hinv : w863653.{u})
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (hV' : (w535969.w016908 S q).v225906)
    (w005108 : (w535969.w016908 S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (w648944 q
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w515628 S q j)).w134221.tow129261
      (w337546.w903342 hinv T A S j).w134221.tow129261) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have w521537 : w337546.w903342 hinv T A S 0
        = w947660.w819959 S.w011900 S.ideal S.mult S.boundary :=
      w461099.w065790 hinv T (fun S₀ _ i => A i S₀) S
    have w876699 : w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w515628 S q 0)
        = w947660.w819959 (w535969.w016908 S q).w011900
            (w535969.w016908 S q).ideal (w535969.w016908 S q).mult
            (w535969.w016908 S q).boundary := by
      rw [w535969.w963900]
      exact w461099.w065790 hinv T (fun S₀ _ i => A i S₀)
        (w535969.w016908 S q)
    rw [w521537, w876699]
    simp only [w947660.w519411.w083339]
    refine ⟨w648944.w921632 q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have w839087 : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have w657588 : AlgebraicGeometry.LocallyOfFiniteType
        ((w337546.w903342 hinv T A S j).proj
            (w337546.w903342 hinv T A S j).length ≫ S.w011900) :=
      w180780.w961802 w254445 S hV _ _ le_rfl
    have w324397 : AlgebraicGeometry.LocallyOfFiniteType
        ((w337546.w903342 hinv T A (w535969.w016908 S q)
              (w535969.w515628 S q j)).proj
            (w337546.w903342 hinv T A (w535969.w016908 S q)
              (w535969.w515628 S q j)).length
          ≫ (w535969.w016908 S q).w011900) :=
      w180780.w961802 w254445 (w535969.w016908 S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have w752591 : (w461099.w187242 S
          (w337546.w903342 hinv T A S j) w657588 [] 0).dim ≤ T.dim :=
      w254445.w499026 (T := T) hV (w337546.w903342 hinv T A S j) w657588 [] 0 w544281
    have w654338 :
        P (w461099.w187242 S (w337546.w903342 hinv T A S j) w657588 [] 0).dim :=
      hmono _ _ w752591 w790002
    have hVU := w337546.w682018 w254445 S hV
      (w337546.w903342 hinv T A S j) w657588
    have w488012 : (w461099.w187242 (w535969.w016908 S q)
          (w337546.w903342 hinv T A (w535969.w016908 S q)
            (w535969.w515628 S q j)) w324397 [] 0).dim ≤ T.dim :=
      w254445.w499026 (T := T) hV'
        (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w515628 S q j))
        w324397 [] 0 w005108
    have w597860 : P (w461099.w187242 (w535969.w016908 S q)
          (w337546.w903342 hinv T A (w535969.w016908 S q)
            (w535969.w515628 S q j)) w324397 [] 0).dim :=
      hmono _ _ w488012 w790002
    have hVU' := w337546.w682018 w254445 (w535969.w016908 S q) hV'
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w515628 S q j))
      w324397
    have w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
        w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => w337546.w387773 S q hV hO x
    have w138506 : w337546.w903342 hinv T A S (j + 1)
        = w302673.w562648 hinv T (fun S₀ _ i => A i S₀) S
            (w337546.w903342 hinv T A S j) [] 0 j :=
      w461099.w526323 hinv T (fun S₀ _ i => A i S₀) S j
    by_cases w372514 : (S.boundary[j]'w839087).comap q = ⊤
    · have w918785 : w535969.w515628 S q (j + 1) = w535969.w515628 S q j :=
        w535969.w507619 S q j w839087 w372514
      rw [w138506, w918785]
      have w992553 : j < ((w337546.w903342 hinv T A S j).boundary
          (w337546.w903342 hinv T A S j).length).length :=
        lt_of_lt_of_le w839087
          (w535969.w148164 S (w337546.w903342 hinv T A S j))
      have w255428 : (((w337546.w903342 hinv T A S j).boundary
              (w337546.w903342 hinv T A S j).length).get ⟨j, w992553⟩).comap D.v387898
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact w535969.w823921 S q
          (w337546.w903342 hinv T A S j)
          (w337546.w903342 hinv T A (w535969.w016908 S q)
            (w535969.w515628 S q j)) D w254445 hV hV' j w839087 w372514
      exact w530533.w365053 P A w865836 j S q
        (w337546.w903342 hinv T A S j)
        (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w515628 S q j))
        D w657588 w254445 (hspec j) hV hm hO w654338 hVU w992553 w255428 hinv T w752591
    · have w918785 : w337546.w903342 hinv T A (w535969.w016908 S q)
            (w535969.w515628 S q (j + 1))
          = w302673.w562648 hinv T (fun S₀ _ i => A i S₀) (w535969.w016908 S q)
              (w337546.w903342 hinv T A (w535969.w016908 S q)
                (w535969.w515628 S q j)) [] 0 (w535969.w515628 S q j) := by
        rw [w535969.w229687 S q j w839087 w372514]
        exact w461099.w526323 hinv T (fun S₀ _ i => A i S₀)
          (w535969.w016908 S q) (w535969.w515628 S q j)
      rw [w138506, w918785]
      exact ⟨w031304.w138777 (P := P) (A := A) (w865836 := w865836) (j := j) (S := S)
        (q := q) (s := w337546.w903342 hinv T A S j)
        (s' := w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w515628 S q j))
        (w063846 := D) (w657588 := w657588) (w324397 := w324397) (hinv := hinv) (T := T)
        (w254445 := w254445) (hspec := hspec j) (w477194 := hspec (w535969.w515628 S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (w494166 := w494166)
        (hj := w839087) (w372514 := w372514) (w654338 := w654338) (hVU := hVU) (w597860 := w597860) (hVU' := hVU')
        (w752591 := w752591) (w488012 := w488012)⟩

def w363304
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (w865836 : w015599.{u})
    (hspec : ∀ i : ℕ, w883508 P i (A i) w865836)
    (hshift : w516871 P A)
    (w254445 : w309387.{u}) (hinv : w863653.{u})
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (hV' : (w535969.w016908 S q).v225906)
    (w005108 : (w535969.w016908 S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    w648944 q
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w515628 S q j)).w134221.tow129261
      (w337546.w903342 hinv T A S j).w134221.tow129261 :=
  (w512193 P hmono A w865836 hspec hshift w254445 hinv T w790002 S q hV hO w544281 hV' w005108
    j hj).some

end w535969

end w947660

end
