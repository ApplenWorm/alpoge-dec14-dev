import Mathlib
import R.M61719
import R.M83154
import R.M97060
import R.M29553
import R.M40628
import R.M99909
import R.M91027
import R.M78032
import R.M28420
import R.M20838
import R.M81686
import R.M85715
import R.M11996
import R.M47791
import R.M49351
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M47130
import R.M62695
import R.M52668
import R.M00782
import R.M89651
import R.M01475
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

def w496400 (P : ℕ → Prop) : Prop :=
  ∀ (R : w933046.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.v225906 → P R.dim →
    (∀ x : ↥R.scheme, w900427 R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.w011900, R.w634298 hft) →
      (R.v288993 L f).v225906 ∧
      P (R.v288993 L f).dim ∧
      (∀ x : ↥(R.v288993 L f).scheme,
        w900427 (R.v288993 L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.v288993 L f).w011900,
        (R.v288993 L f).w634298 hft)

theorem w933046.w099229 (S : w933046.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.v288993 L f).boundary.length = S.boundary.length := by
  have h : (S.v288993 L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.w011900 (w719513 S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.w255844 L f)
  rw [h]
  simp

namespace w822752

private theorem w821374 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.v187345 s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem w817259 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : w129261 X') (s : w129261 X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (w462905 g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.v482225 (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.v482225 (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem w564798
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : w519411 p I m E) (t : w519411 p' I' m' E')
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [w519411.w610928, w519411.w610928] at h

private def w128388
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : w519411 p I m E) (t : w519411 p' I' m' E')
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.w323744 hi)

private theorem w578984
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : w519411 p I m E) (t : w519411 p' I' m' E')
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (h0 : 0 ≤ t.length) :
    w128388 s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem w495719 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (w302673.w664967 s H b).comap (eqToHom hh) = w302673.w664967 s H a := by
  subst hab
  simp

private theorem w809585
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (w947021 : AlgebraicGeometry.Flat g)
    (s : w519411 p I m E) (t : w519411 p' I' m' E')
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      w302673.w664967 t (H.comap g) i
        = (w302673.w664967 s H i).comap (w128388 s t D i hi) := by
  have := w947021
  have hlen := w564798 s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [w302673.w893968, w302673.w893968,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      w578984 s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := w679712 (i + 1) (by omega)
    have := w744165 (i + 1) (by omega)
    have w438106 : AlgebraicGeometry.Flat (w128388 s t D i hle) :=
      D.w147227 i (t.w323744 hle)
    have := w438106
    have hsq : IsPullback (w128388 s t D (i + 1) hi) (t.map i) (s.map i)
        (w128388 s t D i hle) := by
      have h := D.pullback i (t.w607719 hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (w128388 s t D (i + 1) hi) a b (w128388 s t D i hle) →
          IsPullback (w128388 s t D (i + 1) hi) (t.map i) (s.map i) (w128388 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (w519411.w717568 t i)
        (w519411.w717568 s i) h
    have hc : t.center i = (s.center i).comap (w128388 s t D i hle) := by
      have h := D.center_eq i (t.w607719 hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (w128388 s t D i hle) →
          t.center i = (s.center i).comap (w128388 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (w519411.w502449 t i)
        (w519411.w502449 s i) h
    have key := w711354 (s.map i)
      (w128388 s t D i hle) (t.map i) (w128388 s t D (i + 1) hi) hsq (s.center i)
      (w302673.w664967 s H i) (s.w422292 i (by omega))
    rw [w302673.w481804, w302673.w481804, key, ih hle, hc]

private theorem w883748
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (w947021 : AlgebraicGeometry.Flat g)
    (s : w519411 p I m E) (t : w519411 p' I' m' E')
    (D : w462905 g t.w134221.tow129261 s.w134221.tow129261)
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = w128388 s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (w564798 s t D))) :
    w302673.w850510 t (H.comap g)
      = (w302673.w850510 s H).comap top := by
  have h1 := w809585 w947021 s t D w679712 w744165 H t.length le_rfl
  rw [w302673.w205838, w302673.w205838, htop,
    Scheme.IdealSheafData.comap_comp,
    w495719 s H t.length s.length (w564798 s t D)
      (congrArg s.obj (w564798 s t D))]
  exact h1

private theorem w579050
    (hderiv : w367213.{u}) (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T T' : w933046.{u}) (w790002 : P T.dim) (w918001 : P T'.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))]
    (hV' : (S.v288993 L f).v225906)
    (w494166 : ∀ x : ↥(S.v288993 L f).scheme,
      w900427 (S.v288993 L f).ideal x ≤ ((S.v288993 L f).mult : ℕ∞))
    (w878386 : (S.v288993 L f).dim ≤ T'.dim)
    (hbc : w496400.{u} P)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : w519411 (S.v288993 L f).w011900 (S.v288993 L f).ideal
      (S.v288993 L f).mult (S.v288993 L f).boundary)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.v288993 L f).w011900))
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (w622301 : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898)
    (keep j : ℕ)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906)
    (w072234 : (w461099.w187242 (S.v288993 L f) t w324397
      (w134973.w913820 S L f s t D extra) keep).v225906)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (w134973.w913820 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ w385141 ∈ (s.boundary s.length).take keep,
      w185976 (s.ideal s.length) S.mult ∩ (w385141.support : Set ↥(s.obj s.length)) = ∅)
    (w974988 : ∀ w385141 ∈ (t.boundary t.length).take keep,
      w185976 (t.ideal t.length) (S.v288993 L f).mult ∩
        (w385141.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      (w302673.w562648 hinv T' (fun S' _ i => A i S') (S.v288993 L f) t extra'
        keep j).w134221.tow129261
      (w302673.w562648 hinv T (fun S' _ i => A i S') S s extra keep
        j).w134221.tow129261) := by
  subst w622301
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := w254445.w499026 hV s w657588 extra keep w544281
  have w285257 := w254445.w499026 hV' t w324397 (w134973.w913820 S L f s t D extra) keep w878386
  have hP := hmono _ _ hdim w790002
  have hP2 := hmono _ _ w285257 w918001
  have w634857 : ∀ x : ↥(w461099.w187242 S s w657588 extra keep).scheme,
      w900427 (w461099.w187242 S s w657588 extra keep).ideal x
        ≤ ((w461099.w187242 S s w657588 extra keep).mult : ℕ∞) :=
    (w933046.w078772 _).mp
      (w134973.w206861 w254445 S hV hm hO s w657588 extra keep hVc)
  have w427169 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w187242 S s w657588 extra keep).w011900,
      (w461099.w187242 S s w657588 extra keep).w634298 hft :=
    fun _ => w134973.w654306 w254445 S hV hm hO s w657588 extra keep hVc
  obtain ⟨w245832, hPb, w867710, w826361⟩ :=
    hbc (w461099.w187242 S s w657588 extra keep) L f hVc hP w634857 w427169
  exact w134973.w553959 S L f s t D hderiv w254445 hinv P A B j
    (hspec j) T T' extra keep w657588 w324397 hV hm hO
    (w337546.w869912 w254445 S hV s) hV' w494166
    (w337546.w869912 w254445 (S.v288993 L f) hV' t) hdim hP hVc hj hsep
    w285257 hP2 w072234 hj' w974988 w245832 hPb w867710 w826361

private theorem w319512
    (hderiv : w367213.{u}) (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T T' : w933046.{u}) (w790002 : P T.dim) (w918001 : P T'.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))]
    (hV' : (S.v288993 L f).v225906)
    (w494166 : ∀ x : ↥(S.v288993 L f).scheme,
      w900427 (S.v288993 L f).ideal x ≤ ((S.v288993 L f).mult : ℕ∞))
    (w878386 : (S.v288993 L f).dim ≤ T'.dim)
    (hbc : w496400.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (w462905 (pullback.fst S.w011900 (w719513 S.base L f))
        (w302673.w080757 hinv T' (fun S' _ i => A i S')
          (S.v288993 L f) j).w134221.tow129261
        (w302673.w080757 hinv T (fun S' _ i => A i S') S
          j).w134221.tow129261) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [w461099.w065790, w461099.w065790]
    exact w817259 _ _ _
      (w355629 _ _ _ _) (w355629 _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [w461099.w526323, w461099.w526323]
    have w657588 := w180780.w961802 w254445 S hV
      (w302673.w080757 hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have w324397 := w180780.w961802 w254445 (S.v288993 L f) hV'
      (w302673.w080757 hinv T' (fun S' _ i => A i S') (S.v288993 L f) j) _ le_rfl
    exact w579050 hderiv w254445 hinv P hmono A B hspec T T' w790002 w918001 S
      hV hO w544281 L f hV' w494166 w878386 hbc _ _ w657588 w324397 D [] [] rfl 0 j
      (w337546.w682018 w254445 S hV _ w657588)
      (w337546.w682018 w254445 (S.v288993 L f) hV' _ w324397)
      (w821374 S _ j (by omega))
      (w821374 (S.v288993 L f) _ j
        (by rw [w933046.w099229]; omega))
      (w337546.w133280 S _) (w337546.w133280 (S.v288993 L f) _)

private theorem w126017
    (hderiv : w367213.{u}) (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T T' : w933046.{u}) (w790002 : P T.dim) (w918001 : P T'.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))]
    (hV' : (S.v288993 L f).v225906)
    (w494166 : ∀ x : ↥(S.v288993 L f).scheme,
      w900427 (S.v288993 L f).ideal x ≤ ((S.v288993 L f).mult : ℕ∞))
    (w878386 : (S.v288993 L f).dim ≤ T'.dim)
    (hbc : w496400.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    (w837062 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.v288993 L f).w011900],
      w636910 (S.v288993 L f).base (S.v288993 L f).w011900
        (S.v288993 L f).ideal (S.v288993 L f).mult
        (H.comap (pullback.fst S.w011900 (w719513 S.base L f))))
    (w966413 : w059955 (S.v288993 L f).w011900
      [H.comap (pullback.fst S.w011900 (w719513 S.base L f))])
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : w519411 (S.v288993 L f).w011900 (S.v288993 L f).ideal
      (S.v288993 L f).mult (S.v288993 L f).boundary)
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261)
    (hsep : ∀ w385141 ∈ (s.boundary s.length).take S.boundary.length,
      w185976 (s.ideal s.length) S.mult ∩ (w385141.support : Set ↥(s.obj s.length)) = ∅)
    (w974988 : ∀ w385141 ∈ (t.boundary t.length).take S.boundary.length,
      w185976 (t.ideal t.length) (S.v288993 L f).mult ∩
        (w385141.support : Set ↥(t.obj t.length)) = ∅) :
    w095652 (pullback.fst S.w011900 (w719513 S.base L f))
      (w302673.w562648 hinv T' (fun S' _ i => A i S') (S.v288993 L f) t
        [w302673.w850510 t
          (H.comap (pullback.fst S.w011900 (w719513 S.base L f)))]
        S.boundary.length 0).w134221.tow129261
      (w302673.w562648 hinv T (fun S' _ i => A i S') S s
        [w302673.w850510 s H] S.boundary.length 0).w134221.tow129261 := by
  have := hV.w921582
  have := hV'.w921582
  have hlen : (S.v288993 L f).boundary.length = S.boundary.length :=
    w933046.w099229 S L f
  have w657588 := w180780.w961802 w254445 S hV s _ le_rfl
  have w324397 := w180780.w961802 w254445 (S.v288993 L f) hV' t _
    le_rfl
  have w679712 := w337546.w869912 w254445 S hV s
  have w744165 := w337546.w869912 w254445 (S.v288993 L f) hV' t
  have htop : w134973.w051285 S L f s t D
      = w128388 s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (w564798 s t D)) :=
    D.w927902
  have hE : (w302673.w850510 s H).comap (w134973.w051285 S L f s t D)
      = w302673.w850510 t
        (H.comap (pullback.fst S.w011900 (w719513 S.base L f))) :=
    (w883748
      ‹AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))›
      s t D w679712 w744165 H (w134973.w051285 S L f s t D) htop).symm
  have w466022 : w134973.w913820 S L f s t D [w302673.w850510 s H]
      = [w302673.w850510 t
          (H.comap (pullback.fst S.w011900 (w719513 S.base L f)))] := by
    show [(w302673.w850510 s H).comap (w134973.w051285 S L f s t D)] = _
    rw [hE]
  have w742656 : w059955 (s.proj s.length ≫ S.w011900)
      ([w302673.w850510 s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [w302673.w205838]
    exact w347917 w254445 S hV hO H hH s
      (w180780.w501701 S s H w643418) s.length le_rfl
  have w554389 : w059955 (t.proj t.length ≫ (S.v288993 L f).w011900)
      (w134973.w913820 S L f s t D [w302673.w850510 s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [w466022, w302673.w205838, ← hlen]
    exact w347917 w254445 (S.v288993 L f) hV' w494166
      (H.comap (pullback.fst S.w011900 (w719513 S.base L f))) w837062 t
      (w180780.w501701 (S.v288993 L f) t
        (H.comap (pullback.fst S.w011900 (w719513 S.base L f))) w966413) t.length le_rfl
  have w569314 := w180780.w048870 w254445 S hV s w657588
    [w302673.w850510 s H] S.boundary.length w742656
  have w087927 := w180780.w048870 w254445 (S.v288993 L f) hV' t w324397
    (w134973.w913820 S L f s t D [w302673.w850510 s H]) S.boundary.length w554389
  obtain ⟨D2⟩ := w579050 hderiv w254445 hinv P hmono A B hspec T T' w790002
    w918001 S hV hO w544281 L f hV' w494166 w878386 hbc s t w657588 w324397 D [w302673.w850510 s H]
    [w302673.w850510 t
      (H.comap (pullback.fst S.w011900 (w719513 S.base L f)))]
    w466022.symm S.boundary.length 0 w569314 w087927 (by simp) (by simp [w134973.w913820]) hsep w974988
  exact D2.w414253

theorem w548853
    (hderiv : w367213.{u}) (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T T' : w933046.{u}) (w790002 : P T.dim) (w918001 : P T'.dim)
    (S : w933046.{u}) (hV : S.v225906)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w544281 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))]
    (hV' : (S.v288993 L f).v225906)
    (w494166 : ∀ x : ↥(S.v288993 L f).scheme,
      w900427 (S.v288993 L f).ideal x ≤ ((S.v288993 L f).mult : ℕ∞))
    (w005108 : (S.v288993 L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    (w837062 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.v288993 L f).w011900],
      w636910 (S.v288993 L f).base (S.v288993 L f).w011900
        (S.v288993 L f).ideal (S.v288993 L f).mult
        (H.comap (pullback.fst S.w011900 (w719513 S.base L f))))
    (w966413 : w059955 (S.v288993 L f).w011900
      [H.comap (pullback.fst S.w011900 (w719513 S.base L f))])
    (hbc : w496400.{u} P) :
    w095652 (pullback.fst S.w011900 (w719513 S.base L f))
      (w302673.w172145 hinv T' (fun S' _ i => A i S') (S.v288993 L f)
        (H.comap (pullback.fst S.w011900
          (w719513 S.base L f)))).w134221.tow129261
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 := by
  have hlen : (S.v288993 L f).boundary.length = S.boundary.length :=
    w933046.w099229 S L f
  obtain ⟨D⟩ := w319512 hderiv w254445 hinv P hmono A B hspec T T'
    w790002 w918001 S hV hO w544281 L f hV' w494166 w005108 hbc S.boundary.length le_rfl
  have w800431 := w337546.w303491 w254445 hinv P hmono A B hspec T w790002
    S hV hO w544281 H w643418 S.boundary.length le_rfl
  have w010655 := w337546.w303491 w254445 hinv P hmono A B hspec T'
    w918001 (S.v288993 L f) hV' w494166 w005108
    (H.comap (pullback.fst S.w011900 (w719513 S.base L f))) w966413
    (S.v288993 L f).boundary.length le_rfl
  rw [hlen] at w010655
  rw [w461099.w227931, w461099.w227931, hlen]
  exact w126017 hderiv w254445 hinv P hmono A B hspec T T' w790002 w918001 S hV
    hO w544281 L f hV' w494166 w005108 hbc H hH w643418 w837062 w966413
    (w302673.w080757 hinv T (fun S' _ i => A i S') S S.boundary.length)
    (w302673.w080757 hinv T' (fun S' _ i => A i S') (S.v288993 L f)
      S.boundary.length)
    D (w337546.w170747 S _ S.boundary.length w800431.1)
    (w337546.w170747 (S.v288993 L f) _ S.boundary.length w010655.1)

end w822752

end w947660

end
