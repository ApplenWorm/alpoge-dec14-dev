import Mathlib
import R.M61719
import R.M29553
import R.M40628
import R.M10459
import R.M23363
import R.M91027
import R.M78032
import R.M28420
import R.M91976
import R.M11996
import R.M17238
import R.M96559
import R.M47130
import R.M00782
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w462905

theorem v265810 {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : w129261 X'} {s : w129261 X} (D : w462905 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.w011900 i) (s.w011900 i) g :=
    w232367 g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end w462905

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w522593 (u : w519411 p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem w304693 (u : w519411 p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem w040725 (u : w519411 p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end w519411

theorem w095652.v712382 {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : w129261 X'}
    {C₁ C₂ : w129261 X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : w095652 φ B₁ C₁) : w095652 φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem w462905.w433078 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : w129261 X'} {s s' : w129261 X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (w462905 g t s)) : Nonempty (w462905 g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace w134973

@[reducible] noncomputable def w616462 (S : w933046.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : w933046.{u} :=
  S.w140027 Y (g ≫ S.w011900) g

variable (S : w933046.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : w519411 S.w011900 S.ideal S.mult S.boundary)
  (t : w519411 (w616462 S g).w011900 (w616462 S g).ideal (w616462 S g).mult
      (w616462 S g).boundary)
  (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)

include D in
theorem w551017 : t.length = s.length :=
  D.length_eq

noncomputable def w776999 : t.obj t.length ⟶ s.obj s.length :=
  D.v387898

theorem w466650 : w776999 S g s t D = D.v387898 := rfl

@[reducible] noncomputable def w546451 (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (w776999 S g s t D))

private theorem w432341 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.v482225 n) h) ≫ s.w011900 b = s.w011900 a := by
  subst h
  simp

private theorem w344219 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X} (D : w462905 g t s) :
    D.v387898 ≫ s.w011900 s.length = t.w011900 t.length ≫ g := by
  have key := w232367 g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [w462905.w927902, Category.assoc, w432341 s D.length_eq]
  exact key.w

theorem w262081 :
    w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900) =
      t.proj t.length ≫ (g ≫ S.w011900) := by
  have h2 : w776999 S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [w519411.w850957 s s.length,
      w519411.w850957 t t.length]
    exact w344219 D
  have h3 : (w776999 S g s t D ≫ s.proj s.length) ≫ S.w011900
      = (t.proj t.length ≫ g) ≫ S.w011900 :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.w011900) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem w809419 :
    w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900) =
      t.proj t.length ≫ (w616462 S g).w011900 := by
  have h : g ≫ S.w011900 = (w616462 S g).w011900 :=
    (w933046.w757224 S Y (g ≫ S.w011900) g).symm
  refine (w262081 S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem w046827
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem w740472 :
    t.ideal t.length = (s.ideal s.length).comap (w776999 S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := w519411.w311106 (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.tow389887) t D s.w729752.w133838 t.length le_rfl
  refine key.trans ?_
  rw [s.w842932 t.length hL.le]
  exact w046827 s.obj s.ideal hL _

private theorem w684950 {w219224 : Type u} [Field w219224] {w910067 w689064 : Scheme.{u}}
    {qq : w910067 ⟶ Spec (CommRingCat.of w219224)} {gg : w910067 ⟶ w689064} [AlgebraicGeometry.Flat gg]
    {II : w689064.IdealSheafData} {mm : ℕ} {w732858 : List w689064.IdealSheafData} {w396367 : w389887 w689064}
    (tt : w519411 qq (II.comap gg) mm (w732858.map fun A => A.comap gg))
    (w026565 : w462905 gg tt.w134221.tow129261 w396367.v751272)
    (w070265 : ∀ i ≤ w396367.length, AlgebraicGeometry.IsLocallyNoetherian (w396367.obj i))
    (w744165 : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (w396367.w512112 w732858 j).map
        (fun A => A.comap (tt.w801590 w026565 i hi ≫ eqToHom (congrArg (fun n => w396367.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.w285297 w026565 w070265 w744165 i hi

theorem w629402 [AlgebraicGeometry.Flat g]
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (w776999 S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := w684950 (w396367 := s.tow389887) (II := S.ideal) (mm := S.mult)
    (w732858 := S.boundary) (gg := g) t D w679712 w744165 t.length s.length le_rfl hlen
  rw [w519411.w292729 s s.length le_rfl] at key
  exact key

private theorem w637157 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem w005428 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : w129261 X'} {s : w129261 X}
    (D : w462905 g t s) : AlgebraicGeometry.Smooth D.v387898 := by
  rw [w462905.w927902]
  exact w637157 _ _ (w462905.v265810 D t.length le_rfl)

theorem w666592 [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (w776999 S g s t D) := by
  rw [w466650]
  exact w005428 D

private theorem w111025 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem w719440 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : w129261 X'} {s : w129261 X}
    (D : w462905 g t s) : AlgebraicGeometry.Surjective D.v387898 := by
  rw [w462905.w927902]
  exact w111025 _
    (w626638 g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem w111929 [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (w776999 S g s t D) := by
  rw [w466650]
  exact w719440 D

private theorem w161865 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @w460834 k _ _ X p hp I m = @w460834 k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem w252291 [AlgebraicGeometry.Smooth g]
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (w616462 S g).w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906) :
    (w674287 S s w657588).comap (w776999 S g s t D) = w674287 (w616462 S g) t w324397 := by
  have w536100 : w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900)
      = t.proj t.length ≫ (w616462 S g).w011900 := w809419 S g s t D
  have w759487 : t.ideal t.length = (s.ideal s.length).comap (w776999 S g s t D) :=
    w740472 S g s t D
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have h0 := hVc.smooth
    rwa [w046604 S s w657588 extra keep] at h0
  have := w657588
  have := w324397
  have := w666592 S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900)) := by
    rw [w536100]
    exact w324397
  rw [w736841, w736841,
    ← w823034 S.base (s.proj s.length ≫ S.w011900) (w776999 S g s t D)
      (s.ideal s.length) S.mult]
  exact w161865 S.base w536100 _ _ w759487.symm
    (w933046.w805875 S Y (g ≫ S.w011900) g).symm

theorem w872266 [AlgebraicGeometry.Smooth g]
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (w616462 S g).w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906) :
    ((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
          (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
          (w776999 S g s t D)).w430183
        (@List.append (t.obj t.length).IdealSheafData (w546451 S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      w461099.w187242 (w616462 S g) t w324397 (w546451 S g s t D extra) keep := by
  have w173505 : w776999 S g s t D ≫ (s.proj s.length ≫ S.w011900)
      = t.proj t.length ≫ (w616462 S g).w011900 := w809419 S g s t D
  have w547959 : (w674287 S s w657588).comap (w776999 S g s t D) = w674287 (w616462 S g) t w324397 :=
    w252291 S g s t D w657588 w324397 extra keep hVc
  simp only [w461099.w187242, w933046.w140027, w933046.w430183]
  congr 1

private theorem w100379 {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E w488775 : List X₂.IdealSheafData) (w833778 : List X₁.IdealSheafData) (n : ℕ)
    (h : w833778 = w488775.map (fun A' => A'.comap f)) :
    List.map (fun w385141 : X₂.IdealSheafData => w385141.comap f) (E ++ w488775.drop n)
      = List.map (fun w385141 : X₂.IdealSheafData => w385141.comap f) E ++ w833778.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem w505970 {P : ℕ → Prop} {w403562 : ℕ} {A B : w015599.{u}}
    (hspec : w883508 P w403562 A B) (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : T.w498137)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900) (hD : T.w634298 hft)
    (w246939 : w403562 < T.boundary.length)
    (w249891 : Scheme.{u}) (q : w249891 ⟶ Spec (CommRingCat.of T.base)) (h : w249891 ⟶ T.scheme)
    (w387345 : AlgebraicGeometry.Smooth h) (w905690 : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.w011900 = q) (E' : List w249891.IdealSheafData)
    (hbe : w933046.w189128 (T.w140027 w249891 q h).boundary E')
    (w967991 : List.take (w403562 + 1) E' = List.take (w403562 + 1) (T.w140027 w249891 q h).boundary)
    (hV2 : ((T.w140027 w249891 q h).w430183 E').v225906)
    (hP2 : P ((T.w140027 w249891 q h).w430183 E').dim)
    (w087399 : ((T.w140027 w249891 q h).w430183 E').w498137)
    (w567387 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.w140027 w249891 q h).w430183 E').w011900)
    (w750152 : ((T.w140027 w249891 q h).w430183 E').w634298 w567387)
    (w266435 : w403562 < ((T.w140027 w249891 q h).w430183 E').boundary.length) :
    w095652 h (A ((T.w140027 w249891 q h).w430183 E')).tow129261
      (A T).tow129261 := by
  have := w387345
  have := w905690
  exact hspec.w534293 T hV hP hO hD w246939 w249891 q h hq E' hbe w967991 hV2 hP2 w087399 w750152 w266435

theorem w519850 [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (w254445 : w309387.{u}) (hinv : w863653.{u}) (T : w933046.{u})
    (P : ℕ → Prop) (A : ℕ → w015599.{u}) (B : w015599.{u}) (j : ℕ)
    (hspec : w883508 P j (A j) B)
    (rc : (S' : w933046.{u}) → S'.dim ≤ T.dim → ℕ → S'.v623521)
    (hrc : ∀ (S' : w933046.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (w616462 S g).w011900))
    (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (w616462 S g).v225906)
    (w494166 : ∀ x : ↥(w616462 S g).scheme,
      w900427 (w616462 S g).ideal x ≤ (((w616462 S g).mult : ℕ) : ℕ∞))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (w461099.w187242 S s w657588 extra keep).dim ≤ T.dim)
    (hP : P (w461099.w187242 S s w657588 extra keep).dim)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ w385141 ∈ (s.boundary s.length).take keep,
      w185976 (s.ideal s.length) S.mult ∩ (w385141.support : Set ↥(s.obj s.length)) = ∅)
    (w005108 : (w461099.w187242 (w616462 S g) t w324397
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep).dim ≤ T.dim)
    (hP' : P (w461099.w187242 (w616462 S g) t w324397
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep).dim)
    (w072234 : (w461099.w187242 (w616462 S g) t w324397
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep).v225906)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898)
      ((t.boundary t.length).drop keep)).length)
    (w974988 : ∀ w385141 ∈ (t.boundary t.length).take keep,
      w185976 (t.ideal t.length) (w616462 S g).mult ∩
        (w385141.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (w462905 g
      (w302673.w562648 hinv T rc (w616462 S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898)
        keep j).w134221.tow129261
      (w302673.w562648 hinv T rc S s extra keep j).w134221.tow129261) := by
  have w387345 : AlgebraicGeometry.Smooth (w776999 S g s t D) := w666592 S g s t D
  have w905690 : AlgebraicGeometry.Surjective (w776999 S g s t D) := w111929 S g s t D
  have w098827 : (w616462 S g).mult = S.mult :=
    w933046.w805875 S Y (g ≫ S.w011900) g
  have hm' : 1 ≤ (w616462 S g).mult := le_of_le_of_eq hm w098827.symm
  have hb1 : (w461099.w187242 S s w657588 extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have w700477 : ((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
        (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
        (w776999 S g s t D)).boundary
      = w546451 S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (w933046.w970315 (w461099.w187242 S s w657588 extra keep)
        (t.obj t.length)
        (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
        (w776999 S g s t D)).trans ?_
    exact w100379 (w776999 S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (w629402 S g s t D w679712 w744165)
  have hbe : w933046.w189128
      ((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
        (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
        (w776999 S g s t D)).boundary
      (w546451 S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → w933046.w189128 L L' := by
      rintro L L' rfl
      exact w933046.w189128.v419109 L
    exact hrefl _ _ w700477
  have w967991 : List.take (j + 1) (w546451 S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
            (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
            (w776999 S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) w700477.symm
  have w036682 : ((w461099.w187242 S s w657588 extra keep).w140027 (t.obj t.length)
        (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
        (w776999 S g s t D)).w430183
        (w546451 S g s t D extra ++ (t.boundary t.length).drop keep)
      = w461099.w187242 (w616462 S g) t w324397
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep :=
    w872266 S g s t D w657588 w324397 extra keep hVc
  have w594065 : (w461099.w187242 S s w657588 extra keep).w498137 :=
    w206861 w254445 S hV hm hO s w657588 extra keep hVc
  have hD1 := w654306 w254445 S hV hm hO s w657588 extra keep hVc
  have w340651 : j < (w461099.w187242 S s w657588 extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have w405442 := w206861 w254445 (w616462 S g) hV' hm' w494166 t w324397
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep w072234
  have w114685 := w654306 w254445 (w616462 S g) hV' hm' w494166 t w324397
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep w072234
  have w828552 : ∀ T' : w933046.{u},
      T' = w461099.w187242 (w616462 S g) t w324397
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep →
      T'.v225906 ∧ P T'.dim ∧ T'.w498137 ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.w011900, T'.w634298 hft := by
    rintro T' rfl
    exact ⟨w072234, hP', w405442, hj', fun _ => w114685⟩
  obtain ⟨hV2, hP2, w087399, w266435, w750152⟩ := w828552 _ w036682
  have h0 := w505970 hspec (w461099.w187242 S s w657588 extra keep)
      hVc hP w594065 _ hD1 w340651 (t.obj t.length)
      (w776999 S g s t D ≫ (w461099.w187242 S s w657588 extra keep).w011900)
      (w776999 S g s t D) w387345 w905690 rfl
      (w546451 S g s t D extra ++ (t.boundary t.length).drop keep) hbe w967991
      hV2 hP2 w087399 hV2.w921582 (w750152 hV2.w921582) w266435
  have w932553 : w095652 (w776999 S g s t D)
      (A j (w461099.w187242 (w616462 S g) t w324397
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep)).tow129261
      (A j (w461099.w187242 S s w657588 extra keep)).tow129261 :=
    w095652.v712382 (eq_of_heq ((A j).w631708 w036682)) rfl h0
  obtain ⟨w591736, w478351, -⟩ := w063499 w254445 hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep w657588 hdim hP hVc hj hsep
  obtain ⟨w883271, w971312, -⟩ := w063499 w254445 hinv T P A B j hspec rc hrc (w616462 S g)
    hV' hm' w494166 t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898) keep
    w324397 w005108 hP' w072234 hj' w974988
  rw [w478351, w971312]
  refine ⟨(w519411.w851975 g s _ t _ hinv D ?_).w071544⟩
  exact (w095652.v712382
    (w389887.w053695 _ _ _ _ _ w883271).symm
    (w389887.w053695 _ _ _ _ _ w591736).symm
    ((w932553.w548173 (w389887.w978116 _).symm).w661406
      (w389887.w978116 _).symm)).w071544

end w134973

end w947660

end
