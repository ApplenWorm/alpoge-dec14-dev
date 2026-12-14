import Mathlib
import R.M97060
import R.M29553
import R.M99909
import R.M91027
import R.M81686
import R.M37858
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M15555
import R.M47130
import R.M62695
import R.M52668
import R.M87116
import R.M44925
import R.M89651
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w266125

theorem w672329
    (w254445 : _root_.w947660.w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (w865836 : w015599.{u})
    (hspec : ∀ i : ℕ, w883508 P i (A i) w865836)
    (hshift : w516871 P A)
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (w535969.w016908 S q).v225906)
    (w005108 : (w535969.w016908 S q).dim ≤ T.dim)
    (w837062 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (w535969.w016908 S q).w011900],
      w636910 (w535969.w016908 S q).base
        (w535969.w016908 S q).w011900 (w535969.w016908 S q).ideal
        (w535969.w016908 S q).mult (H.comap q))
    (w966413 : w059955 (w535969.w016908 S q).w011900 [H.comap q]) :
    w543961 q
      (w302673.w172145 hinv T (fun S₀ _ i => A i S₀)
        (w535969.w016908 S q) (H.comap q)).w134221.tow129261
      (w302673.w172145 hinv T (fun S₀ _ i => A i S₀) S H).w134221.tow129261 := by
  have w810971 : w535969.w515628 S q S.boundary.length
      = (w535969.w016908 S q).boundary.length := w535969.w706058 S q
  have w888382 := w535969.w363304 P hmono A w865836 hspec hshift w254445 hinv T w790002 S q hV hO
    w544281 hV' w005108 S.boundary.length le_rfl
  rw [w810971] at w888382
  have w657588 : AlgebraicGeometry.LocallyOfFiniteType
      ((w337546.w903342 hinv T A S S.boundary.length).proj
        (w337546.w903342 hinv T A S S.boundary.length).length ≫ S.w011900) :=
    w180780.w961802 w254445 S hV _ _ le_rfl
  have w324397 : AlgebraicGeometry.LocallyOfFiniteType
      ((w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w016908 S q).boundary.length).proj
        (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w016908 S q).boundary.length).length
        ≫ (w535969.w016908 S q).w011900) :=
    w180780.w961802 w254445 (w535969.w016908 S q) hV' _ _
      le_rfl
  have hF := w337546.w303491 w254445 hinv P hmono A w865836 hspec T w790002 S
    hV hO w544281 H w643418 S.boundary.length le_rfl
  have hF' := w337546.w303491 w254445 hinv P hmono A w865836 hspec T w790002
    (w535969.w016908 S q) hV' (w337546.w387773 S q hV hO) w005108 (H.comap q)
    w966413 (w535969.w016908 S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    w337546.w387773 S q hV hO
  have w752591 : (w461099.w187242 S
      (w337546.w903342 hinv T A S S.boundary.length) w657588
      [w302673.w850510 (w337546.w903342 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    w254445.w499026 hV _ w657588 _ _ w544281
  have w654338 : P (w461099.w187242 S
      (w337546.w903342 hinv T A S S.boundary.length) w657588
      [w302673.w850510 (w337546.w903342 hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ w752591 w790002
  have w626535 : w059955
      ((w337546.w903342 hinv T A S S.boundary.length).proj
        (w337546.w903342 hinv T A S S.boundary.length).length ≫ S.w011900)
      ([w302673.w850510 (w337546.w903342 hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((w337546.w903342 hinv T A S S.boundary.length).boundary
            (w337546.w903342 hinv T A S S.boundary.length).length)) := by
    simpa [w302673.w205838] using
      w347917 w254445 S hV hO H (@hH hV.w921582)
        (w337546.w903342 hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := w180780.w048870 w254445 S hV
    (w337546.w903342 hinv T A S S.boundary.length) w657588
    [w302673.w850510 (w337546.w903342 hinv T A S S.boundary.length) H]
    S.boundary.length w626535
  have w488012 : (w461099.w187242 (w535969.w016908 S q)
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length) w324397
      [w302673.w850510 (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length) (H.comap q)]
      (w535969.w016908 S q).boundary.length).dim ≤ T.dim :=
    w254445.w499026 hV' _ w324397 _ _ w005108
  have w597860 : P (w461099.w187242 (w535969.w016908 S q)
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length) w324397
      [w302673.w850510 (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length) (H.comap q)]
      (w535969.w016908 S q).boundary.length).dim := hmono _ _ w488012 w790002
  have w524578 : w059955
      ((w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length).proj
        (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w016908 S q).boundary.length).length
        ≫ (w535969.w016908 S q).w011900)
      ([w302673.w850510 (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w016908 S q).boundary.length) (H.comap q)] ++
        List.drop (w535969.w016908 S q).boundary.length
          ((w337546.w903342 hinv T A (w535969.w016908 S q)
            (w535969.w016908 S q).boundary.length).boundary
            (w337546.w903342 hinv T A (w535969.w016908 S q)
              (w535969.w016908 S q).boundary.length).length)) := by
    simpa [w302673.w205838] using
      w347917 w254445 (w535969.w016908 S q) hV'
        (w337546.w387773 S q hV hO) (H.comap q) (@w837062 hV'.w921582)
        (w337546.w903342 hinv T A (w535969.w016908 S q)
          (w535969.w016908 S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := w180780.w048870 w254445 (w535969.w016908 S q) hV'
    (w337546.w903342 hinv T A (w535969.w016908 S q)
      (w535969.w016908 S q).boundary.length) w324397
    [w302673.w850510 (w337546.w903342 hinv T A (w535969.w016908 S q)
      (w535969.w016908 S q).boundary.length) (H.comap q)]
    (w535969.w016908 S q).boundary.length w524578
  have hsep : w180780.w738144 S
      (w337546.w903342 hinv T A S S.boundary.length) S.boundary.length := hF.1
  have w974988 : w180780.w738144 (w535969.w016908 S q)
      (w337546.w903342 hinv T A (w535969.w016908 S q)
        (w535969.w016908 S q).boundary.length)
      (w535969.w016908 S q).boundary.length := hF'.1
  simp only [w461099.w227931]
  exact w124750.w848496 (P := P) (A := A) (w865836 := w865836) (S := S) (q := q)
    (s := w337546.w903342 hinv T A S S.boundary.length)
    (s' := w337546.w903342 hinv T A (w535969.w016908 S q)
      (w535969.w016908 S q).boundary.length)
    (w063846 := w888382) (w657588 := w657588) (w324397 := w324397) (hinv := hinv) (T := T) (w254445 := w254445)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (w494166 := w494166)
    (w752591 := w752591) (w654338 := w654338) (hVU := hVU) (w488012 := w488012) (w597860 := w597860) (hVU' := hVU')
    (hsep := hsep) (w974988 := w974988)

theorem w170106
    (w254445 : _root_.w947660.w309387.{u})
    (w080853 : _root_.w947660.w938805.w223084)
    (w033259 : _root_.w947660.w337546.w234254.{u})
    (w896177 : _root_.w947660.w337546.w859371.{u})
    (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (w865836 : w015599.{u})
    (hspec : ∀ i : ℕ, w883508 P i (A i) w865836)
    (hshift : w516871 P A)
    (T T' : w933046.{u}) (w790002 : P T.dim) (w918001 : P T'.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (w383580 : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (w535969.w016908 S q).v225906)
    (w005108 : (w535969.w016908 S q).dim ≤ T'.dim)
    (w837062 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (w535969.w016908 S q).w011900],
      w636910 (w535969.w016908 S q).base
        (w535969.w016908 S q).w011900 (w535969.w016908 S q).ideal
        (w535969.w016908 S q).mult (H.comap q))
    (w966413 : w059955 (w535969.w016908 S q).w011900 [H.comap q]) :
    w543961 q
      (w302673.w172145 hinv T' (w026138 A T')
        (w535969.w016908 S q) (H.comap q)).w134221.tow129261
      (w302673.w172145 hinv T (w026138 A T) S H).w134221.tow129261 := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [w048001 w254445 hinv A T T' hle S hV w544281 H]
    exact w672329 w254445 hinv P hmono A w865836 hspec hshift T' w918001 S hV hO
      (le_trans w544281 hle) H hH w643418 q hV' w005108 w837062 w966413
  · rw [w048001 w254445 hinv A T' T hle (w535969.w016908 S q) hV' w005108
      (H.comap q)]
    exact w672329 w254445 hinv P hmono A w865836 hspec hshift T w790002 S hV hO w544281
      H hH w643418 q hV' (le_trans w005108 hle) w837062 w966413

end w266125

end w947660

end
