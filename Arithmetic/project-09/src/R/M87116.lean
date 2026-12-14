import Mathlib
import R.M29553
import R.M91027
import R.M28420
import R.M99844
import R.M16430
import R.M04346
import R.M81686
import R.M85715
import R.M11996
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M58775
import R.M47130
import R.M62695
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

namespace w124750

variable (P : ℕ → Prop) (A : ℕ → w015599.{u}) (w865836 : w015599.{u})
  (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : w519411 S.w011900 S.ideal S.mult S.boundary)
  (s' : w519411 (w535969.w016908 S q).w011900 (w535969.w016908 S q).ideal
      (w535969.w016908 S q).mult (w535969.w016908 S q).boundary)
  (w063846 : w648944 q s'.w134221.tow129261 s.w134221.tow129261)
  (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
  (w324397 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (w535969.w016908 S q).w011900))

theorem w699870
    (w254445 : w309387.{u})
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (H : S.scheme.IdealSheafData) :
    w302673.w850510 s' (H.comap q)
      = (w302673.w850510 s H).comap w063846.v387898 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : w302673.w850510 s' (H.comap q) = s'.v412612 s'.length (H.comap q) := by
    rw [w302673.w205838, w180780.w819105]
  have h2 : w302673.w850510 s H = s.v412612 s.length H := by
    rw [w302673.w205838, w180780.w819105]
  rw [h1, h2]
  exact (w535969.w194532 S q s s' w063846 w254445 hV hV' H).symm

include w063846 in
theorem w848496
    (hinv : w863653.{u}) (T : w933046.{u})
    (w254445 : w309387.{u})
    (hspec : w883508 P 0 (A 0) w865836)
    (H : S.scheme.IdealSheafData)
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w752591 : (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).dim ≤ T.dim)
    (w654338 : P (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).dim)
    (hVU : (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).v225906)
    (w488012 : (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).dim ≤ T.dim)
    (w597860 : P (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).dim)
    (hVU' : (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).v225906)
    (hsep : w180780.w738144 S s S.boundary.length)
    (w974988 : w180780.w738144 (w535969.w016908 S q) s'
      (w535969.w016908 S q).boundary.length) :
    w543961 q
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) (w535969.w016908 S q) s'
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length 0).w134221.tow129261
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) S s
        [w302673.w850510 s H] S.boundary.length 0).w134221.tow129261 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have w035855 : AlgebraicGeometry.Smooth w063846.v387898 := w648944.w005428 w063846
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) :=
    w180780.w748699 w254445 S hV s s.length le_rfl
  have w911764 : w302673.w850510 s' (H.comap q)
      = (w302673.w850510 s H).comap w063846.v387898 :=
    w699870 S q s s' w063846 w254445 hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap w063846.v387898)
      [w302673.w850510 s H] = [w302673.w850510 s' (H.comap q)] :=
    congrArg (fun Z => [Z]) w911764.symm
  have w551031 : w933046.w189128
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap w063846.v387898)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (w535969.w016908 S q).boundary.length (s'.boundary s'.length)) :=
    w535969.w853425
      (w535969.w072333 S q s s' w063846 w254445 hV hV')
  have e1 : ((w461099.w187242 S s w657588 [w302673.w850510 s H]
        S.boundary.length).w140027 (s'.obj s'.length)
      (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
        S.boundary.length).w011900) w063846.v387898).boundary
      = List.map (fun D => D.comap w063846.v387898)
        (w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length).boundary :=
    w933046.w970315 _ _ _ _
  have e2 := w461099.w007961 S s w657588
    [w302673.w850510 s H] S.boundary.length
  have w694113 := w461099.w007961 (w535969.w016908 S q) s' w324397
    [w302673.w850510 s' (H.comap q)] (w535969.w016908 S q).boundary.length
  have hbe : w933046.w189128
      ((w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length).w140027 (s'.obj s'.length)
        (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length).w011900) w063846.v387898).boundary
      (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).boundary := by
    rw [e1, e2, w694113, w911764]
    exact w535969.w651389 w551031
  have w967991 : List.take (0 + 1)
        (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).boundary
      = List.take (0 + 1)
        ((w461099.w187242 S s w657588 [w302673.w850510 s H]
            S.boundary.length).w140027 (s'.obj s'.length)
          (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
            S.boundary.length).w011900) w063846.v387898).boundary := by
    have t : [w302673.w850510 s' (H.comap q)]
        = [(w302673.w850510 s H).comap w063846.v387898] := congrArg (fun Z => [Z]) w911764
    rw [e1, e2, w694113]
    exact t
  have w328980 : 0 < (w461099.w187242 S s w657588 [w302673.w850510 s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have w176143 : 0 < (w461099.w187242 (w535969.w016908 S q) s' w324397
      [w302673.w850510 s' (H.comap q)]
      (w535969.w016908 S q).boundary.length).boundary.length := by
    rw [w694113]
    simp
  have w535117 := w134973.w206861 w254445 S hV hm hO s w657588
    [w302673.w850510 s H] S.boundary.length hVU
  have w641463 := w134973.w654306 w254445 S hV hm hO s w657588
    [w302673.w850510 s H] S.boundary.length hVU
  have w976258 := w134973.w206861 w254445 (w535969.w016908 S q) hV' hm w494166 s'
    w324397 [w302673.w850510 s' (H.comap q)]
    (w535969.w016908 S q).boundary.length hVU'
  have hpb := w535969.w846176 S q s s' w063846 w254445 hV hV' w657588 w324397 w387345
    [w302673.w850510 s H] S.boundary.length
    (w535969.w016908 S q).boundary.length
  have w148147 : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap w063846.v387898)
          [w302673.w850510 s H])
        (List.drop (w535969.w016908 S q).boundary.length (s'.boundary s'.length))
      = (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (w535969.w016908 S q).boundary.length (s'.boundary s'.length)))
      hlist).trans w694113.symm
  have w503342 :
      ((w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length).w140027 (s'.obj s'.length)
        (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length).w011900) w063846.v387898).w430183
        (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).boundary
      = w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length :=
    ((congrArg (fun L =>
        ((w461099.w187242 S s w657588 [w302673.w850510 s H]
            S.boundary.length).w140027 (s'.obj s'.length)
          (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
            S.boundary.length).w011900) w063846.v387898).w430183 L) w148147).symm.trans hpb).trans
      (congrArg (fun E => w461099.w187242 (w535969.w016908 S q) s' w324397 E
        (w535969.w016908 S q).boundary.length) hlist)
  have w351408 : ∀ W : w933046.{u},
      W = w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length → W.v225906 := by
    intro W hW
    subst hW
    exact hVU'
  have w509811 : ∀ W : w933046.{u},
      W = w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact w597860
  have w290855 : ∀ W : w933046.{u},
      W = w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length → W.w498137 := by
    intro W hW
    subst hW
    exact w976258
  have w012406 : ∀ W : w933046.{u},
      W = w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact w176143
  have w137259 : ∀ W : w933046.{u},
      W = w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.w011900, W.w634298 hft := by
    intro W hW hft
    subst hW
    exact w134973.w654306 w254445 (w535969.w016908 S q) hV' hm w494166 s' w324397
      [w302673.w850510 s' (H.comap q)]
      (w535969.w016908 S q).boundary.length hVU'
  have w128106 := @w883508.w903435 P 0 (A 0) w865836 hspec
    (w461099.w187242 S s w657588 [w302673.w850510 s H] S.boundary.length)
    hVU w654338 w535117 w641463 w328980 (s'.obj s'.length)
    (w063846.v387898 ≫ (w461099.w187242 S s w657588 [w302673.w850510 s H]
      S.boundary.length).w011900) w063846.v387898 (w648944.w005428 w063846) rfl
    (w461099.w187242 (w535969.w016908 S q) s' w324397
      [w302673.w850510 s' (H.comap q)]
      (w535969.w016908 S q).boundary.length).boundary
    hbe w967991 (w351408 _ w503342) (w509811 _ w503342) (w290855 _ w503342) (w137259 _ w503342 _)
    (w012406 _ w503342)
  have hp : w063846.v387898 ≫ (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).w011900
      = (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).w011900 :=
    (congrArg (fun mm => w063846.v387898 ≫ mm)
        (w461099.w273132 S s w657588
          [w302673.w850510 s H] S.boundary.length)).trans
      ((w535969.w344219 S q s s' w063846).trans
        (w461099.w273132 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).symm)
  have hI : (w461099.w187242 S s w657588 [w302673.w850510 s H]
        S.boundary.length).ideal.comap w063846.v387898
      = (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap w063846.v387898)
        (w134973.w722761 S s w657588
          [w302673.w850510 s H] S.boundary.length)).trans
      ((w535969.w225987 S q s s' w063846 w254445 hV hV' w657588 w324397 w387345).trans
        (w134973.w722761 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).symm)
  have w304552 : (w461099.w187242 S s w657588 [w302673.w850510 s H]
        S.boundary.length).mult
      = (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length).mult :=
    (w461099.w218998 S s w657588
        [w302673.w850510 s H] S.boundary.length).trans
      (w461099.w218998 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).symm
  have inner : w543961 w063846.v387898
      (A 0 (w461099.w187242 (w535969.w016908 S q) s' w324397
          [w302673.w850510 s' (H.comap q)]
          (w535969.w016908 S q).boundary.length)).tow129261
      (A 0 (w461099.w187242 S s w657588 [w302673.w850510 s H]
          S.boundary.length)).tow129261 :=
    w249665 (A 0) _ _ _ _ w063846.v387898 _ _ _ _ _ _ _ _ hp hI w304552 rfl w128106
  have w295235 : 0 < ([w302673.w850510 s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have w865211 : 0 < ([w302673.w850510 s' (H.comap q)] ++
      (s'.boundary s'.length).drop (w535969.w016908 S q).boundary.length).length := by simp
  obtain ⟨w062960, heq, -⟩ := w134973.w063499 w254445 hinv T P A w865836 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [w302673.w850510 s H] S.boundary.length w657588 w752591 w654338 hVU w295235
    (w337546.w170747 S s S.boundary.length hsep)
  obtain ⟨w342583, heq', -⟩ := w134973.w063499 w254445 hinv T P A w865836 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (w535969.w016908 S q) hV' hm w494166 s'
    [w302673.w850510 s' (H.comap q)] (w535969.w016908 S q).boundary.length
    w324397 w488012 w597860 hVU' w865211
    (w337546.w170747 (w535969.w016908 S q) s'
      (w535969.w016908 S q).boundary.length w974988)
  rw [heq, heq']
  exact w490613 q s _ s' _ hinv w063846
    (inner.w469216.some.tov999155)

include w063846 in
def w568501
    (hinv : w863653.{u}) (T : w933046.{u})
    (w254445 : w309387.{u})
    (hspec : w883508 P 0 (A 0) w865836)
    (H : S.scheme.IdealSheafData)
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w752591 : (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).dim ≤ T.dim)
    (w654338 : P (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).dim)
    (hVU : (w461099.w187242 S s w657588
        [w302673.w850510 s H] S.boundary.length).v225906)
    (w488012 : (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).dim ≤ T.dim)
    (w597860 : P (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).dim)
    (hVU' : (w461099.w187242 (w535969.w016908 S q) s' w324397
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length).v225906)
    (hsep : w180780.w738144 S s S.boundary.length)
    (w974988 : w180780.w738144 (w535969.w016908 S q) s'
      (w535969.w016908 S q).boundary.length) :
    w648944 q
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) (w535969.w016908 S q) s'
        [w302673.w850510 s' (H.comap q)]
        (w535969.w016908 S q).boundary.length 0).w134221.tow129261
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) S s
        [w302673.w850510 s H] S.boundary.length 0).w134221.tow129261 :=
  (w543961.w469216
    (w848496 (P := P) (A := A) (w865836 := w865836) (S := S) (q := q)
      (s := s) (s' := s') (w063846 := w063846) (w657588 := w657588) (w324397 := w324397)
      (hinv := hinv) (T := T) (w254445 := w254445) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (w494166 := w494166)
      (w752591 := w752591) (w654338 := w654338) (hVU := hVU)
      (w488012 := w488012) (w597860 := w597860) (hVU' := hVU')
      (hsep := hsep) (w974988 := w974988))).some

end w124750

end w947660

end
