import Mathlib
import R.M29553
import R.M78985
import R.M91027
import R.M68916
import R.M28420
import R.M99844
import R.M16430
import R.M04346
import R.M81686
import R.M11996
import R.M92362
import R.M49351
import R.M17238
import R.M29989
import R.M96559
import R.M58775
import R.M47130
import R.M44925
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M16639
import R.M27649

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w031304

private theorem w177324 {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem w137535 {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : w933046.w189128 L₁ L₂') :
    w933046.w189128 L₁ L₂ := by
  subst h
  exact hbe

private theorem w602204 {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : w933046.w189128 L₁' L₂') :
    w933046.w189128 L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem w604923 {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (w106491 : w129261 X₀)
    {t₁ t₂ : w129261 Y₀} (h : t₁ = t₂) (hp : w543961 φ t₁ w106491) :
    w543961 φ t₂ w106491 := by
  subst h
  exact hp

private theorem w490359 (F : w015599.{u}) {X₀ : Scheme.{u}}
    (w106491 : w129261 X₀) {T₁ T₂ : w933046.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : w543961 φ₁ (F T₁).tow129261 w106491) :
    w543961 φ₂ (F T₂).tow129261 w106491 := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem w282037 {T₁ T₂ : w933046.{u}} (h : T₁ = T₂) (w573381 : T₂.v225906) :
    T₁.v225906 := by
  subst h
  exact w573381

private theorem w933789 {T₁ T₂ : w933046.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem w364696 {T₁ T₂ : w933046.{u}} (h : T₁ = T₂)
    (ho : T₂.w498137) : T₁.w498137 := by
  subst h
  exact ho

private theorem w989231 {T₁ T₂ : w933046.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.w011900) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.w011900 := by
  subst h
  exact h₂

private theorem w366818 {T₁ T₂ : w933046.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.w011900)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.w011900)
    (hd : T₂.w634298 h₂) : T₁.w634298 h₁ := by
  subst h
  exact hd

private theorem w534840
    (P : ℕ → Prop) (A : ℕ → w015599.{u}) (j c : ℕ)
    (hshift : w516871 P A)
    (W : w933046.{u}) (w325611 : P W.dim) (w214008 : W.w498137)
    (w662947 : AlgebraicGeometry.LocallyOfFiniteType W.w011900) (w285079 : W.w634298 w662947)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (w385141 : W.scheme.IdealSheafData)
    (w781016 : w933046.w189128 E₁ E₁')
    (w741257 : w933046.w189128 E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.w430183 (E₁ ++ w385141 :: E₂)).v225906)
    (hV2 : (W.w430183 (E₁' ++ w385141 :: E₂')).v225906)
    {X₀ : Scheme.{u}} (φ : (W.w430183 (E₁ ++ w385141 :: E₂)).scheme ⟶ X₀)
    (w106491 : w129261 X₀)
    (w275348 : w543961 φ (A j (W.w430183 (E₁ ++ w385141 :: E₂))).tow129261 w106491) :
    w543961 φ (A c (W.w430183 (E₁' ++ w385141 :: E₂'))).tow129261 w106491 := by
  have w214820 := hshift.shift W w325611 w214008 w662947 w285079 E₁ E₂ E₁' E₂' w385141 w781016 w741257 hV1 hV2
  rw [hlen, hlen'] at w214820
  exact w543961.v230986 w275348 w214820

private theorem w376581
    (P : ℕ → Prop) (A : ℕ → w015599.{u}) (w865836 : w015599.{u}) (j c : ℕ)
    (hspec : w883508 P j (A j) w865836) (hshift : w516871 P A)
    (V : w933046.{u}) (w036701 : V.v225906) (hP : P V.dim) (hO : V.w498137)
    (w705559 : AlgebraicGeometry.LocallyOfFiniteType V.w011900) (w826361 : V.w634298 w705559)
    (Y : Scheme.{u}) (w115766 : Y ⟶ Spec (CommRingCat.of V.base)) (w428092 : Y ⟶ V.scheme)
    (w387345 : AlgebraicGeometry.Smooth w428092) (w566506 : w428092 ≫ V.w011900 = w115766)
    (LT : List Y.IdealSheafData)
    (w492995 : ((V.w140027 Y w115766 w428092).w430183 LT).v225906)
    (hP' : P ((V.w140027 Y w115766 w428092).w430183 LT).dim)
    (w494166 : ((V.w140027 Y w115766 w428092).w430183 LT).w498137)
    (w543500 : AlgebraicGeometry.LocallyOfFiniteType
      ((V.w140027 Y w115766 w428092).w430183 LT).w011900)
    (w541904 : ((V.w140027 Y w115766 w428092).w430183 LT).w634298 w543500)
    (w249175 : List V.scheme.IdealSheafData) (w833823 : V.boundary = w249175)
    (w459757 : j < w249175.length) (w798550 : c < LT.length)
    (w515234 : (w249175[j]'w459757).comap w428092 = LT[c]'w798550)
    (w491845 : w933046.w189128 (w249175.map (fun D => D.comap w428092)) LT)
    (hpre : w933046.w189128 ((w249175.take j).map (fun D => D.comap w428092)) (LT.take c))
    (w479733 : w933046.w189128 ((w249175.drop (j + 1)).map (fun D => D.comap w428092))
      (LT.drop (c + 1))) :
    w543961 w428092 (A c ((V.w140027 Y w115766 w428092).w430183 LT)).tow129261
      (A j V).tow129261 := by
  have := w387345
  have w045083 : (V.w140027 Y w115766 w428092).boundary = w249175.map (fun D => D.comap w428092) :=
    (w933046.w970315 V Y w115766 w428092).trans
      (congrArg (List.map (fun D => D.comap w428092)) w833823)
  have w772488 : j < V.boundary.length := by
    rw [w833823]
    exact w459757
  have w611033 : (w249175.map (fun D => D.comap w428092)).length = w249175.length := by simp
  have w804329 : (V.w140027 Y w115766 w428092).boundary.length = w249175.length := by
    rw [w045083]
    exact w611033
  have w635034 : j < (V.w140027 Y w115766 w428092).boundary.length := by
    rw [w804329]
    exact w459757
  have w755951 : P (V.w140027 Y w115766 w428092).dim := hP'
  have w290829 : (V.w140027 Y w115766 w428092).w498137 := w494166
  have w662947 : AlgebraicGeometry.LocallyOfFiniteType (V.w140027 Y w115766 w428092).w011900 := w543500
  have w102958 : (V.w140027 Y w115766 w428092).w634298 w662947 := w541904
  have w034465 : w933046.w189128 LT (V.w140027 Y w115766 w428092).boundary :=
    w137535 LT (V.w140027 Y w115766 w428092).boundary
      (w249175.map (fun D => D.comap w428092)) w045083 w491845.symm
  have w807895 : (V.w140027 Y w115766 w428092).v225906 :=
    w933046.w855075 ((V.w140027 Y w115766 w428092).w430183 LT)
      (V.w140027 Y w115766 w428092).boundary w492995 w034465
  have w354026 : (w249175.take j).map (fun D => D.comap w428092) ++ (LT[c]'w798550)
        :: (w249175.drop (j + 1)).map (fun D => D.comap w428092) = w249175.map (fun D => D.comap w428092) := by
    rw [← w515234]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap w428092))
      (w177324 w249175 j w459757)
    simpa only [List.map_append, List.map_cons] using h
  have w811850 : LT.take c ++ (LT[c]'w798550) :: LT.drop (c + 1) = LT :=
    w177324 LT c w798550
  have w697950 : (V.w140027 Y w115766 w428092).w430183
        ((w249175.take j).map (fun D => D.comap w428092) ++ (LT[c]'w798550)
          :: (w249175.drop (j + 1)).map (fun D => D.comap w428092)) = V.w140027 Y w115766 w428092 :=
    (congrArg (w933046.w430183 (V.w140027 Y w115766 w428092))
      (w354026.trans w045083.symm)).trans (w933046.w964544 _)
  have w923767 : (V.w140027 Y w115766 w428092).w430183
        (LT.take c ++ (LT[c]'w798550) :: LT.drop (c + 1))
      = (V.w140027 Y w115766 w428092).w430183 LT :=
    congrArg (w933046.w430183 (V.w140027 Y w115766 w428092)) w811850
  have w354491 := hspec.w377132 V w036701 hP hO w826361 w772488 Y w115766 w428092 w566506 w807895 w755951 w290829 w102958 w635034
  have w633733 : w543961 w428092
      (A j ((V.w140027 Y w115766 w428092).w430183
        ((w249175.take j).map (fun D => D.comap w428092) ++ (LT[c]'w798550)
          :: (w249175.drop (j + 1)).map (fun D => D.comap w428092)))).tow129261
      (A j V).tow129261 :=
    w604923 w428092 (A j V).tow129261
      (eq_of_heq ((A j).w631708 w697950.symm)) w354491
  have hV1 : ((V.w140027 Y w115766 w428092).w430183
      ((w249175.take j).map (fun D => D.comap w428092) ++ (LT[c]'w798550)
        :: (w249175.drop (j + 1)).map (fun D => D.comap w428092))).v225906 := by
    rw [w697950]
    exact w807895
  have hV2 : ((V.w140027 Y w115766 w428092).w430183
      (LT.take c ++ (LT[c]'w798550) :: LT.drop (c + 1))).v225906 := by
    rw [w923767]
    exact w492995
  have w760557 : ((w249175.take j).map (fun D => D.comap w428092)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have w803582 : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := w534840 P A j c hshift (V.w140027 Y w115766 w428092) w755951 w290829 w662947 w102958
    ((w249175.take j).map (fun D => D.comap w428092)) ((w249175.drop (j + 1)).map (fun D => D.comap w428092))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'w798550) hpre w479733 w760557 w803582 hV1 hV2 w428092
    (A j V).tow129261 w633733
  exact w604923 w428092 (A j V).tow129261
    (eq_of_heq ((A c).w631708 w923767)) hres

variable (P : ℕ → Prop) (A : ℕ → w015599.{u}) (w865836 : w015599.{u}) (j : ℕ)
  (S : w933046.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : w519411 S.w011900 S.ideal S.mult S.boundary)
  (s' : w519411 (w535969.w016908 S q).w011900 (w535969.w016908 S q).ideal
      (w535969.w016908 S q).mult (w535969.w016908 S q).boundary)
  (w063846 : w648944 q s'.w134221.tow129261 s.w134221.tow129261)
  (w657588 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
  (w324397 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (w535969.w016908 S q).w011900))

theorem w977763
    (w254445 : w309387.{u})
    (hspec : w883508 P j (A j) w865836)
    (hshift : w516871 P A)
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w372514 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (w654338 : P (w461099.w187242 S s w657588 [] 0).dim)
    (hVU : (w461099.w187242 S s w657588 [] 0).v225906)
    (w597860 : P (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).dim)
    (hVU' : (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).v225906) :
    w543961 w063846.v387898
      (A (w535969.w515628 S q j)
        (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0)).tow129261
      (A j (w461099.w187242 S s w657588 [] 0)).tow129261 := by
  classical
  have w770258 : AlgebraicGeometry.Flat q := inferInstance
  have w581193 : AlgebraicGeometry.Smooth w063846.v387898 := w063846.w005428
  have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.w011900) := by
    have w119043 := hVU.smooth
    rwa [w134973.w046604] at w119043
  have w990778 := w535969.w846176 S q s s' w063846 w254445 hV hV' w657588 w324397 w387345 [] 0 0
  have w535117 := w134973.w206861 w254445 S hV hm hO s w657588 [] 0 hVU
  have w641463 := w134973.w654306 w254445 S hV hm hO s w657588 [] 0 hVU
  have w976258 := w134973.w206861 w254445 (w535969.w016908 S q) hV' hm w494166 s'
    w324397 [] 0 hVU'
  have w980329 := w134973.w654306 w254445 (w535969.w016908 S q) hV' hm w494166 s'
    w324397 [] 0 hVU'
  have w623420 : (w461099.w187242 S s w657588 [] 0).boundary = s.boundary s.length := by
    simp
  have w005394 : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (w535969.w148164 S s)
  have w798550 : w535969.w515628 S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (w535969.w068033 S q j hj w372514)
      (w535969.w148164 (w535969.w016908 S q) s')
  have w515234 : ((s.boundary s.length)[j]'w005394).comap w063846.v387898
      = (s'.boundary s'.length)[w535969.w515628 S q j]'w798550 :=
    w535969.w911116 S q s s' w063846 w254445 hV hV' j hj w372514
  have w491845 : w933046.w189128
      ((s.boundary s.length).map (fun D => D.comap w063846.v387898)) (s'.boundary s'.length) :=
    ((w535969.w071282 S q s s' w063846 w254445 hV hV').2).symm
  have hpre : w933046.w189128
      (((s.boundary s.length).take j).map (fun D => D.comap w063846.v387898))
      ((s'.boundary s'.length).take (w535969.w515628 S q j)) :=
    w535969.w871375 S q s s' w063846 w254445 hV hV' j (le_of_lt hj)
  have w249690 : w933046.w189128
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap w063846.v387898))
      ((s'.boundary s'.length).take (w535969.w515628 S q j + 1)) := by
    have hh := w535969.w871375 S q s s' w063846 w254445 hV hV' (j + 1) hj
    rwa [w535969.w229687 S q j hj w372514] at hh
  have w288326 : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap w063846.v387898)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap w063846.v387898)
      = (s.boundary s.length).map (fun D => D.comap w063846.v387898) := by
    rw [← List.map_append, List.take_append_drop]
  have w680804 : (s'.boundary s'.length).take (w535969.w515628 S q j + 1)
        ++ (s'.boundary s'.length).drop (w535969.w515628 S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := w602204 _ _ _ _ w288326 w680804 w491845
  have w479733 := w535969.w317220 happ w249690
  have w604932 := w282037 w990778 hVU'
  have w841428 := w933789 w990778 P w597860
  have w028045 := w364696 w990778 w976258
  have w069252 := w989231 w990778 hVU'.w921582
  have w775889 := w366818 w990778 w069252 hVU'.w921582 w980329
  have hinner := w376581 P A w865836 j (w535969.w515628 S q j) hspec hshift
    (w461099.w187242 S s w657588 [] 0) hVU w654338 w535117 hVU.w921582 w641463
    (s'.obj s'.length) (w063846.v387898 ≫ (w461099.w187242 S s w657588 [] 0).w011900)
    w063846.v387898 w581193 rfl (s'.boundary s'.length)
    w604932 w841428 w028045 w069252 w775889
    (s.boundary s.length) w623420 w005394 w798550 w515234 w491845 hpre w479733
  exact w490359 (A (w535969.w515628 S q j))
    (A j (w461099.w187242 S s w657588 [] 0)).tow129261 w990778 w063846.v387898 w063846.v387898
    HEq.rfl hinner

include w063846 in
theorem w363169
    (hinv : w863653.{u}) (T : w933046.{u})
    (w254445 : w309387.{u})
    (hspec : w883508 P j (A j) w865836)
    (w477194 : w883508 P (w535969.w515628 S q j)
      (A (w535969.w515628 S q j)) w865836)
    (hshift : w516871 P A)
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w372514 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (w654338 : P (w461099.w187242 S s w657588 [] 0).dim)
    (hVU : (w461099.w187242 S s w657588 [] 0).v225906)
    (w597860 : P (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).dim)
    (hVU' : (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).v225906)
    (w752591 : (w461099.w187242 S s w657588 [] 0).dim ≤ T.dim)
    (w488012 : (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).dim ≤ T.dim) :
    w543961 q
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) (w535969.w016908 S q) s'
        [] 0 (w535969.w515628 S q j)).w134221.tow129261
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).w134221.tow129261 := by
  classical
  have w246939 : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (w535969.w148164 S s)
  have w195113 : w535969.w515628 S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (w535969.w068033 S q j hj w372514)
      (w535969.w148164 (w535969.w016908 S q) s')
  obtain ⟨w062960, w214820, -⟩ := w134973.w063499 w254445 hinv T P A w865836 j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 w657588 w752591 w654338 hVU w246939 (by simp)
  obtain ⟨w342583, w421363, -⟩ := w134973.w063499 w254445 hinv T P A w865836
    (w535969.w515628 S q j) w477194 (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (w535969.w016908 S q) hV' hm w494166 s' [] 0 w324397 w488012 w597860 hVU' w195113 (by simp)
  rw [w214820, w421363]
  refine w924570 q s _ s' _ hinv w063846 ?_
  exact w648944.tov999155
    (w543961.w469216
      (w977763 (P := P) (A := A) (w865836 := w865836) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (w063846 := w063846) (w657588 := w657588) (w324397 := w324397) (w254445 := w254445)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (w494166 := w494166) (hj := hj) (w372514 := w372514) (w654338 := w654338) (hVU := hVU) (w597860 := w597860)
        (hVU' := hVU'))).some

include w063846 in
def w138777
    (hinv : w863653.{u}) (T : w933046.{u})
    (w254445 : w309387.{u})
    (hspec : w883508 P j (A j) w865836)
    (w477194 : w883508 P (w535969.w515628 S q j)
      (A (w535969.w515628 S q j)) w865836)
    (hshift : w516871 P A)
    (hV : S.v225906) (hV' : (w535969.w016908 S q).v225906)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (w494166 : ∀ x : ↥(w535969.w016908 S q).scheme,
      w900427 (w535969.w016908 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w372514 : (S.boundary[j]'hj).comap q ≠ ⊤)
    (w654338 : P (w461099.w187242 S s w657588 [] 0).dim)
    (hVU : (w461099.w187242 S s w657588 [] 0).v225906)
    (w597860 : P (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).dim)
    (hVU' : (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).v225906)
    (w752591 : (w461099.w187242 S s w657588 [] 0).dim ≤ T.dim)
    (w488012 : (w461099.w187242 (w535969.w016908 S q) s' w324397 [] 0).dim ≤ T.dim) :
    w648944 q
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) (w535969.w016908 S q) s'
        [] 0 (w535969.w515628 S q j)).w134221.tow129261
      (w302673.w562648 hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).w134221.tow129261 :=
  (w543961.w469216
    (w363169 (P := P) (A := A) (w865836 := w865836) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (w063846 := w063846) (w657588 := w657588) (w324397 := w324397)
      (hinv := hinv) (T := T) (w254445 := w254445) (hspec := hspec) (w477194 := w477194)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (w494166 := w494166)
      (hj := hj) (w372514 := w372514) (w654338 := w654338) (hVU := hVU) (w597860 := w597860) (hVU' := hVU')
      (w752591 := w752591) (w488012 := w488012))).some

end w031304

end w947660

end
