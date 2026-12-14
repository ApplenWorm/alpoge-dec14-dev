import Mathlib
import R.M61719
import R.M26590
import R.M29553
import R.M40628
import R.M17658
import R.M10459
import R.M91027
import R.M78032
import R.M28420
import R.M11996
import R.M92362
import R.M17238
import R.M96559
import R.M47130
import R.M00782
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

private theorem w565858 {X Y : Scheme.{u}} (q : X ⟶ Y) (w046264 : List Y.IdealSheafData) :
    (w046264.map (fun A => A.comap q)).prod = w046264.prod.comap q := by
  induction w046264 with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.w918994, ih]

private theorem w396179 {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem w968529 {X Y Z : Scheme.{u}} (b : w129261 X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.v482225 i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.w011900 i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.v482225 n) h)) v (b.w011900 j) g := by
  subst h
  simpa using hp

private theorem w382685 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (w056248 w053045 : List X.IdealSheafData) (w862183 w809348 : List Y.IdealSheafData) (keep : ℕ)
    (hE : w862183 = w056248.map (fun A => A.comap g)) (hB : w809348 = w053045.map (fun A => A.comap g)) :
    w862183 ++ w809348.drop keep = (w056248 ++ w053045.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem w114516 {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    w933046.mk k X q I m E = w933046.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem w589282 {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : w129261 X'} {s : w129261 X} (hd : w095652 g t s) :
    w095652 g' t s := by
  subst h
  exact hd

private theorem w194826 {T T' : w933046.{u}} (h : T = T') (w573381 : T'.v225906) :
    T.v225906 := by
  subst h
  exact w573381

private theorem w650919 (P : ℕ → Prop) {T T' : w933046.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem w705379 {T T' : w933046.{u}} (h : T = T')
    (ho : T'.w498137) : T.w498137 := by
  subst h
  exact ho

private theorem w303166 {T T' : w933046.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem w285610 {T T' : w933046.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900)
    (w661649 : AlgebraicGeometry.LocallyOfFiniteType T'.w011900)
    (hd : T'.w634298 w661649) : T.w634298 hft := by
  subst h
  exact hd

private theorem w750143 (A : w015599.{u})
    {T T' : w933046.{u}} (h : T = T')
    {X : Scheme.{u}} {B : w129261 X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : w095652 φ (A T).tow129261 B) :
    w095652 φ' (A T').tow129261 B := by
  subst h
  cases hφ
  exact hd

private def w289194 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : w129261 X'} {s s' : w129261 X} (ht : t = t') (hs : s = s')
    (D : w462905 g t s) : w462905 g t' s' := by
  subst ht
  subst hs
  exact D

private theorem w703541 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : w519411 p I m E} {a' b' : w519411 p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : w095652 g a'.w134221.tow129261 a.w134221.tow129261) :
    w095652 g b'.w134221.tow129261 b.w134221.tow129261 := by
  subst ha
  subst ha'
  exact H

def w367213 : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (w043532 : X ⟶ Spec (CommRingCat.of k)) (w864074 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth w043532] [AlgebraicGeometry.LocallyOfFiniteType w043532]
    [AlgebraicGeometry.Smooth w864074] [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (q : Y ⟶ X),
    IsPullback q w864074 w043532 (w719513 k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        w636749 L w864074 r (I.comap q) = (w636749 k w043532 r I).comap q

theorem w625343 (hderiv : w367213.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (w043532 : X ⟶ Spec (CommRingCat.of k)) (w864074 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth w043532] [AlgebraicGeometry.LocallyOfFiniteType w043532]
    [AlgebraicGeometry.Smooth w864074] [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (q : Y ⟶ X) (hq : IsPullback q w864074 w043532 (w719513 k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    w460834 L w864074 (I.comap q) m = (w460834 k w043532 I m).comap q := by
  rw [w338057, w338057, w616736, w616736, Scheme.IdealSheafData.w097186]
  refine iSup_congr fun c => ?_
  rw [← w565858 q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y w043532 w864074 q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.w074049]

namespace w519411

theorem w289107 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : w519411 p I m E)
    (u : w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : w519411 p' I' m' E')
    (u' : w519411 (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : w863653.{u})
    (D : w462905 g s'.w134221.tow129261 s.w134221.tow129261)
    (D' : w462905 D.v387898 u'.w134221.tow129261 u.w134221.tow129261) :
    w095652 g ((s'.v986445 u' hinv).w134221.tow129261)
      ((s.v986445 u hinv).w134221.tow129261) :=
  w947660.w851975 (g := g) s.tow389887 u.tow389887 s'.tow389887
    u'.tow389887 D D'

end w519411

namespace w134973

variable (S : w933046.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : w519411 S.w011900 S.ideal S.mult S.boundary)
  (t : w519411 (S.v288993 L f).w011900 (S.v288993 L f).ideal
      (S.v288993 L f).mult (S.v288993 L f).boundary)

theorem w928066
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261) :
    t.length = s.length := by
  have h : t.w134221.length = s.w134221.length := D.length_eq
  rw [w519411.w610928, w519411.w610928] at h
  exact h

noncomputable def w051285
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261) :
    t.obj t.length ⟶ s.obj s.length :=
  D.v387898

theorem w952862
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261) :
    w051285 S L f s t D = D.v387898 := rfl

@[reducible] noncomputable def w913820
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261)
    (w046264 : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  w046264.map (fun A => A.comap (w051285 S L f s t D))

theorem w553959
    (D : w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.w011900 (w719513 S.base L f))]
    (hderiv : w367213.{u}) (w254445 : w309387.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (A : ℕ → w015599.{u}) (w912200 : w015599.{u}) (j : ℕ)
    (hspec : w883508 P j (A j) w912200)
    (T T' : w933046.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (w324397 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.v288993 L f).w011900))
    (hV : S.v225906) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w679712 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.v288993 L f).v225906)
    (w494166 : ∀ x : ↥(S.v288993 L f).scheme,
      w900427 (S.v288993 L f).ideal x ≤ ((S.v288993 L f).mult : ℕ∞))
    (w744165 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (w461099.w187242 S s w657588 extra keep).dim ≤ T.dim)
    (hP : P (w461099.w187242 S s w657588 extra keep).dim)
    (hVc : (w461099.w187242 S s w657588 extra keep).v225906)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ w385141 ∈ (s.boundary s.length).take keep,
      w185976 (s.ideal s.length) S.mult ∩ (w385141.support : Set ↥(s.obj s.length)) = ∅)
    (w005108 : (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).dim)
    (w072234 : (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).v225906)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (w913820 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (w974988 : ∀ w385141 ∈ (t.boundary t.length).take keep,
      w185976 (t.ideal t.length) (S.v288993 L f).mult ∩
        (w385141.support : Set ↥(t.obj t.length)) = ∅)
    (w245832 : ((w461099.w187242 S s w657588 extra keep).v288993 L f).v225906)
    (hPb : P ((w461099.w187242 S s w657588 extra keep).v288993 L f).dim)
    (w867710 : ∀ x : ↥((w461099.w187242 S s w657588 extra keep).v288993 L f).scheme,
      w900427 ((w461099.w187242 S s w657588 extra keep).v288993 L f).ideal x ≤
        ((w461099.w187242 S s w657588 extra keep).mult : ℕ∞))
    (w826361 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((w461099.w187242 S s w657588 extra keep).v288993 L f).w011900,
      ((w461099.w187242 S s w657588 extra keep).v288993 L f).w634298 hft) :
    Nonempty (w462905 (pullback.fst S.w011900 (w719513 S.base L f))
      (w302673.w562648 hinv T' (fun S' _ i => A i S') (S.v288993 L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.v387898)
        keep j).w134221.tow129261
      (w302673.w562648 hinv T (fun S' _ i => A i S') S s extra keep
        j).w134221.tow129261) := by
  classical
  have hlen : t.length = s.length := w928066 S L f s t D
  have hm' : 1 ≤ (S.v288993 L f).mult := hm
  have hbe : w913820 S L f s t D extra = extra.map (fun A => A.comap D.v387898) := rfl
  obtain ⟨w815365, heq1, -⟩ :=
    w134973.w063499 w254445 hinv T P A w912200 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep w657588 hdim hP hVc hj hsep
  obtain ⟨w399803, heq2, -⟩ :=
    w134973.w063499 w254445 hinv T' P A w912200 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.v288993 L f) hV' hm' w494166 t (w913820 S L f s t D extra) keep
      w324397 w005108 hP' w072234 hj' w974988
  have hcz : CharZero S.base := hV.charZero
  have w759798 : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.w011900 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have w539105 : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.v288993 L f).w011900 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    w072234.smooth
  have w168527 : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.w011900 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    w657588
  have w244065 : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.v288993 L f).w011900 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    w324397
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.w134221.tow129261.w011900 t.length)
      (s.w134221.tow129261.w011900 t.length)
      (pullback.fst S.w011900 (w719513 S.base L f)) :=
    w232367
      (pullback.fst S.w011900 (w719513 S.base L f))
      t.w134221.tow129261 s.w134221.tow129261 t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have w727447 := w968529 s.w134221.tow129261 hlen hbase
  have w534472 := w727447.paste_vert
    (IsPullback.of_hasPullback S.w011900 (w719513 S.base L f))
  have e1 : t.w134221.tow129261.w011900 t.length = t.proj t.length :=
    w519411.w559401 t t.length
  have e2 : s.w134221.tow129261.w011900 s.length = s.proj s.length :=
    w519411.w559401 s s.length
  have hsq : IsPullback D.v387898 (t.proj t.length ≫ (S.v288993 L f).w011900)
      (s.proj s.length ≫ S.w011900) (w719513 S.base L f) := by
    rw [← e1, ← e2]
    exact w534472
  have w896916 : IsPullback D.v387898 (t.proj t.length ≫ (S.v288993 L f).w011900)
      (w461099.w187242 S s w657588 extra keep).w011900
      (w719513 (w461099.w187242 S s w657588 extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (w461099.w187242 S s w657588 extra keep).w011900
          (w719513 (w461099.w187242 S s w657588 extra keep).base L f),
        (e.hom ≫ pullback.fst (w461099.w187242 S s w657588 extra keep).w011900
            (w719513 (w461099.w187242 S s w657588 extra keep).base L f) = D.v387898) ∧
          (e.hom ≫ pullback.snd (w461099.w187242 S s w657588 extra keep).w011900
              (w719513 (w461099.w187242 S s w657588 extra keep).base L f)
            = t.proj t.length ≫ (S.v288993 L f).w011900) :=
    ⟨w896916.isoPullback, w896916.isoPullback_hom_fst, w896916.isoPullback_hom_snd⟩
  have w195417 : IsIso ι.hom := inferInstance
  have w588608 : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have w688068 : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have w157548 := (w519411.w832926 s).w133838
  have hpi := w519411.w311106 (d := s.tow389887) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.w011900 (w719513 S.base L f)) t D w157548
    t.length le_rfl
  have hpb := w519411.w285297 (d := s.tow389887) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.w011900 (w719513 S.base L f)) t D w679712 w744165
    t.length le_rfl
  have w527694 : w519411.w801590 (q := (S.v288993 L f).w011900)
      (g := pullback.fst S.w011900 (w719513 S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.tow389887) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.v387898 := rfl
  have w049603 : t.ideal t.length = (s.ideal s.length).comap D.v387898 := by
    refine hpi.trans ?_
    rw [w519411.w512469 s t.length (le_of_eq hlen),
      w519411.w304693 s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) w527694
  have w998807 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.v387898) := by
    refine hpb.trans ?_
    rw [w519411.w660809 s t.length (le_of_eq hlen),
      w519411.w040725 s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) w527694
  have w797189 := w625343 hderiv S.base L f
    (s.proj s.length ≫ S.w011900) (t.proj t.length ≫ (S.v288993 L f).w011900)
    D.v387898 hsq (s.ideal s.length) S.mult
  have w759487 : (w461099.w187242 (S.v288993 L f) t w324397
        (w913820 S L f s t D extra) keep).ideal
      = ((w461099.w187242 S s w657588 extra keep).v288993 L f).ideal.comap ι.hom := by
    have hA : ((w461099.w187242 S s w657588 extra keep).v288993 L f).ideal.comap ι.hom
        = (w134973.w674287 S s w657588).comap D.v387898 := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (w933046.w013492 (w461099.w187242 S s w657588 extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (w461099.w187242 S s w657588 extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.v387898)
        (w134973.w722761 S s w657588 extra keep)
    have hB : (w461099.w187242 (S.v288993 L f) t w324397
          (w913820 S L f s t D extra) keep).ideal
        = (w134973.w674287 S s w657588).comap D.v387898 := by
      rw [w134973.w722761 (S.v288993 L f) t w324397 (w913820 S L f s t D extra) keep,
        w134973.w736841 (S.v288993 L f) t w324397, w134973.w736841 S s w657588,
        w049603]
      exact w797189
    exact hB.trans hA.symm
  have w700477 : (w461099.w187242 (S.v288993 L f) t w324397
        (w913820 S L f s t D extra) keep).boundary
      = (((w461099.w187242 S s w657588 extra keep).v288993 L f).boundary).map
          (fun w385141 => w385141.comap ι.hom) := by
    have r1 : (((w461099.w187242 S s w657588 extra keep).v288993 L f).boundary).map
          (fun w385141 => w385141.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.v387898) := by
      refine Eq.trans (congrArg (fun l => l.map (fun w385141 => w385141.comap ι.hom))
        (w933046.w255844
          (w461099.w187242 S s w657588 extra keep) L f)) ?_
      refine Eq.trans (w396179 ι.hom
        (pullback.fst (w461099.w187242 S s w657588 extra keep).w011900
          (w719513 (w461099.w187242 S s w657588 extra keep).base L f))
        (w461099.w187242 S s w657588 extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (w461099.w187242 S s w657588 extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.v387898))
        (w461099.w007961 S s w657588 extra keep)
    have r2 : (w461099.w187242 (S.v288993 L f) t w324397
          (w913820 S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.v387898) := by
      refine Eq.trans (w461099.w007961 (S.v288993 L f) t w324397
        (w913820 S L f s t D extra) keep) ?_
      exact w382685 D.v387898 extra (s.boundary s.length)
        (w913820 S L f s t D extra) (t.boundary t.length) keep hbe w998807
    exact r2.trans r1.symm
  have w026443 : ((w461099.w187242 S s w657588 extra keep).v288993 L f).w140027
        (t.obj t.length)
        (w461099.w187242 (S.v288993 L f) t w324397
          (w913820 S L f s t D extra) keep).w011900 ι.hom
      = w461099.w187242 (S.v288993 L f) t w324397 (w913820 S L f s t D extra) keep :=
    w114516 _ w759487.symm rfl w700477.symm
  have w911764 : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w187242 S s w657588 extra keep).w011900 := hVc.w921582
  have w594065 : (w461099.w187242 S s w657588 extra keep).w498137 :=
    w134973.w206861 w254445 S hV hm hO s w657588 extra keep hVc
  have hD1 : (w461099.w187242 S s w657588 extra keep).w634298 w911764 :=
    w134973.w654306 w254445 S hV hm hO s w657588 extra keep hVc
  have hj1 : j < (w461099.w187242 S s w657588 extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (w461099.w007961 S s w657588 extra keep)).symm
  have w321502 : ((w461099.w187242 S s w657588 extra keep).v288993 L f).w498137 :=
    (w933046.w078772 _).mpr w867710
  have w152875 : ((w461099.w187242 S s w657588 extra keep).v288993 L f).boundary.length
      = (w461099.w187242 S s w657588 extra keep).boundary.length :=
    (congrArg List.length
      (w933046.w255844 (w461099.w187242 S s w657588 extra keep) L f)).trans
      (List.length_map _)
  have w357702 :
      j < ((w461099.w187242 S s w657588 extra keep).v288993 L f).boundary.length :=
    lt_of_lt_of_eq hj1 w152875.symm
  have hbc := hspec.w503202 (w461099.w187242 S s w657588 extra keep)
    hVc hP w594065 hD1 hj1 L f w245832 hPb w321502 (w826361 w245832.w921582) w357702
  have w087399 : (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).w498137 :=
    w134973.w206861 w254445 (S.v288993 L f) hV' hm' w494166 t w324397
      (w913820 S L f s t D extra) keep w072234
  have w953626 : (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).w634298 w072234.w921582 :=
    w134973.w654306 w254445 (S.v288993 L f) hV' hm' w494166 t w324397
      (w913820 S L f s t D extra) keep w072234
  have hj2 : j < (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (w461099.w007961 (S.v288993 L f) t w324397
        (w913820 S L f s t D extra) keep)).symm
  have w105936 := @w883508.w025229 P j (A j) w912200 hspec
    ((w461099.w187242 S s w657588 extra keep).v288993 L f) w245832 hPb w321502
    (w826361 w245832.w921582) w357702 (t.obj t.length)
    (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep).w011900
    ι.hom w588608 w688068 hsnd
    (w194826 w026443 w072234) (w650919 P w026443 hP')
    (w705379 w026443 w087399)
    (w285610 w026443 _ _ w953626)
    (w303166 w026443 hj2)
  have w805141 : w095652 ι.hom
      (A j (w461099.w187242 (S.v288993 L f) t w324397
        (w913820 S L f s t D extra) keep)).tow129261
      (A j ((w461099.w187242 S s w657588 extra keep).v288993 L f)).tow129261 :=
    w750143 (A j) w026443 (HEq.refl ι.hom) w105936
  have hcomp := w589282 hfst (w805141.comp hbc)
  have w008639 := (hcomp.w548173 (w389887.w978116 _).symm).w661406
    (w389887.w978116 _).symm
  have w400209 := w389887.w053695
    (w389887.w572565 (A j (w461099.w187242 S s w657588 extra keep)).tow129261)
    (s.proj s.length ≫ S.w011900) (s.ideal s.length) S.mult (s.boundary s.length) w815365
  have w238992 := w389887.w053695
    (w389887.w572565 (A j (w461099.w187242 (S.v288993 L f) t w324397
      (w913820 S L f s t D extra) keep)).tow129261)
    (t.proj t.length ≫ (S.v288993 L f).w011900) (t.ideal t.length) (S.v288993 L f).mult
    (t.boundary t.length) w399803
  have w750152 := w289194 w238992.symm w400209.symm w008639.w071544
  have main := w703541 heq1.symm heq2.symm
    (w519411.w289107
      (pullback.fst S.w011900 (w719513 S.base L f)) s _ t _ hinv D w750152)
  exact ⟨main.w071544⟩

end w134973

end w947660

end
