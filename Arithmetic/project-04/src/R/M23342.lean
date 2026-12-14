import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M10459
import R.M91027
import R.M49707
import R.M56247
import R.M05604
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M94993
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w254030 {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : w129261 X')
    (B : w129261 X) (h : w095652 φ B' B) :
    w095652 φ (w389887.w572565 B').v751272 (w389887.w572565 B).v751272 := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have w403622 : (w389887.w572565 B').v751272.length = B'.length := by
    rw [w389887.w390034, w389887.w196063]
  have w894817 : (w389887.w572565 B).v751272.length = B.length := by
    rw [w389887.w390034, w389887.w196063]
  refine ⟨by rw [w403622, w894817, hlen], fun i hi => σ i (hi.trans_eq w403622), ?_, ?_, ?_⟩
  · simp only [w389887.w635713, w389887.w853430]
    exact h0
  · intro i hi
    simp only [w389887.w901122, w389887.w488157]
    exact hpb i (hi.trans_eq w403622)
  · intro i hi
    simp only [w389887.w459070, w389887.w939963]
    exact hc i (hi.trans_eq w403622)

theorem w095652.w673309 {A B : w933046.{u}} (φ : A.scheme ⟶ B.scheme)
    (w975141 : A.v623521) (w131807 : B.v623521)
    (h : w095652 φ w975141.tow129261 w131807.tow129261) :
    w095652 φ (w519411.w673309 w975141).tow389887.v751272
      (w519411.w673309 w131807).tow389887.v751272 := by
  rw [w519411.w544967 w975141,
    w519411.w544967 w131807]
  exact w254030 φ _ _ h

theorem w389887.w874011 {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (w518767 : Z = Z')
    (w512847 : w718279 (𝟙 X) Z) (hZ' : w718279 (𝟙 X) Z') (d : w389887 X) :
    (w389887.w705578 Z w512847 d).v751272 = (w389887.w705578 Z' hZ' d).v751272 := by
  subst w518767
  rfl

structure w100059 : Prop where
  w036035 : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace w027093

structure w002063 (n : ℕ) (L : w015599.{u}) (j : ℕ) : Prop where
  w986965 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
      (w564960 : w933046.w189128 (T.w140027 Y q h).boundary E')
      (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
      (hV' : ((T.w140027 Y q h).w430183 E').v225906)
      (w394587 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
      (w561346 : ((T.w140027 Y q h).w430183 E').w498137)
      (w779099 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
      (w618255 : j < E'.length)
      (w982125 : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty)
      (w880133 : w411115 T j hj = ⊤)
      (w334739 : w411115 ((T.w140027 Y q h).w430183 E') j w618255 = ⊤),
      w095652
        (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
          (w060630 T j hj Y q h E' w618255 w967991))
        (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
        (L (w838976 T j hj)).tow129261
  w544941 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
      (w564960 : w933046.w189128 (T.w140027 Y q h).boundary E')
      (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
      (hV' : ((T.w140027 Y q h).w430183 E').v225906)
      (w394587 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
      (w561346 : ((T.w140027 Y q h).w430183 E').w498137)
      (w779099 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
      (w618255 : j < E'.length)
      (w982125 : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty)
      (w880133 : w411115 T j hj ≠ ⊤)
      (w334739 : w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
        (w411115 T j hj).comap h),
      w095652
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h (E'.get ⟨j, w618255⟩)
          (w060630 T j hj Y q h E' w618255 w967991))
        (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
        (L (w410139 T j hj)).tow129261

def w057400 (hres : w818840.{u}) (L : w015599.{u}) (j : ℕ)
    (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := w298381 T hV
  (w411115 T j hj = ⊤ ∧
      ∃ (hpr : (w519411.w673309 (L (w838976 T j hj))).w467916)
        (w062960 : (w663906 hres w901071 T j hj (w411859 T)
            (w207566 T) (L (w838976 T j hj)) hpr).w817765
            T.w011900 T.ideal T.mult T.boundary),
        v791119 hres w901071 T (fun S _ => L S) j =
          ((w663906 hres w901071 T j hj (w411859 T)
              (w207566 T) (L (w838976 T j hj)) hpr).w796055
              T.w011900 T.ideal T.mult T.boundary w062960).w134221) ∨
    (w411115 T j hj ≠ ⊤ ∧
      ∃ (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
        (hpr : (w519411.w673309 (L (w410139 T j hj))).w467916)
        (w062960 : (w389887.w705578 (w411115 T j hj) hb
            (w663906 hres w901071 T j hj (w006557 T j hj)
              (w969189 T j hj) (L (w410139 T j hj)) hpr)).w817765
            T.w011900 T.ideal T.mult T.boundary),
        v791119 hres w901071 T (fun S _ => L S) j =
          ((w389887.w705578 (w411115 T j hj) hb
              (w663906 hres w901071 T j hj (w006557 T j hj)
                (w969189 T j hj) (L (w410139 T j hj)) hpr)).w796055
              T.w011900 T.ideal T.mult T.boundary w062960).w134221)

theorem w231936 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w294255.{u}) (w827350 : w100059.{u}) (n : ℕ) (L : w015599.{u})
    (j : ℕ) (w800715 : w002063 n L j)
    (w353262 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w057400 hres L j T hV hj)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (w634891 : T.w634298 hV.w921582) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (T.w140027 Y q h).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (hV' : ((T.w140027 Y q h).w430183 E').v225906)
    (w005108 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
    (w494166 : ((T.w140027 Y q h).w430183 E').w498137)
    (w586251 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length) :
    w095652 h
      (((w605563 hres).w645358 L j
        ((T.w140027 Y q h).w430183 E')).tow129261)
      (((w605563 hres).w645358 L j T).tow129261) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := w298381 T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.w140027 Y q h).w430183 E').scheme :=
    w298381 _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := w298381 _ hV'
  have : AlgebraicGeometry.Flat h := w827350.w036035 T.scheme Y h inferInstance
  rw [w131387 hres L j ((T.w140027 Y q h).w430183 E'),
    w131387 hres L j T]
  by_cases hcs : w185976 T.ideal T.mult = ∅
  · have w316976 : w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [w888245 hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [w506201 hres w901071
        ((T.w140027 Y q h).w430183 E') (fun S _ => L S) j w618255 w316976,
      w506201 hres w901071 T
        (fun S _ => L S) j hj hcs]
    exact w095652.w991559 h _ _ rfl rfl
  · have w405342 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have w576710 : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := w405342
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [w888245 hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : w411115 ((T.w140027 Y q h).w430183 E') j w618255
        = (w411115 T j hj).comap h :=
      hbc.w457346 T hV Y q h hq E' w550553 j hj w618255 w967991 hV'
    have w941848 := w353262 T hV hj hdim hO w634891 w405342
    have w293186 := w353262 ((T.w140027 Y q h).w430183 E') hV' w618255 w005108 w494166 w586251 w576710
    unfold w057400 at w941848 w293186
    rcases w941848 with ⟨w512847, hpr, w276816, w424931⟩ | ⟨w512847, hb, hpr, w276816, w424931⟩
    · rcases w293186 with ⟨hZ', w713911, w453534, w146890⟩ | ⟨hZ', w212117, w047392, w453534, w393944⟩
      · rw [w424931, w146890, w389887.w053695,
          w389887.w053695]
        exact w828552.w205893 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
          (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
            (w060630 T j hj Y q h E' w618255 w967991))
          ((w366125 hbc T j hj (w411859 T) (w207566 T) Y h
            (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991)).flip)
          (w519411.w673309 (L (w838976 T j hj))).tow389887
          (w519411.w673309
            (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255))).tow389887
          hpr w713911
          (w095652.w673309 _ _ _
            (w800715.w986965 T hV hdim hO w634891 hj w405342 Y q h hq E' w550553 w967991
              hV' w005108 w494166 w586251 w618255 w576710 w512847 hZ'))
      · exfalso
        have htc : (w411115 T j hj).comap h = ⊤ := by
          rw [w512847]
          simp
        exact hZ' (hpre.trans htc)
    · rcases w293186 with ⟨hZ', w047392, w453534, w393944⟩ | ⟨w334739, hb', w713911, w453534, w146890⟩
      · have hcontra : (w411115 T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (w359671 hbc                  h (w411115 T j hj) w512847)
      · rw [w424931, w146890, w389887.w053695,
          w389887.w053695]
        have w549568 : w718279 (𝟙 Y) ((w411115 T j hj).comap h) :=
          w693892 hres w828552 j T Y q h E' hV' hj w618255 hpre
        have w767336 := w828552.w205893 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
          (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
            (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
          ((w366125 hbc T j hj (w006557 T j hj) (w969189 T j hj) Y h
            (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991)).flip)
          (w519411.w673309 (L (w410139 T j hj))).tow389887
          (w519411.w673309
            (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255))).tow389887
          hpr w713911
          (w095652.w673309 _ _ _
            (w800715.w544941 T hV hdim hO w634891 hj w405342 Y q h hq E' w550553 w967991
              hV' w005108 w494166 w586251 w618255 w576710 w512847 hpre))
        have key := w767336.w705578 (w411115 T j hj) hb w549568
        rw [w389887.w874011 hpre hb' w549568
          (w663906 hres w901071
            ((T.w140027 Y q h).w430183 E') j w618255
            (w006557 ((T.w140027 Y q h).w430183 E') j w618255)
            (w969189 ((T.w140027 Y q h).w430183 E') j w618255)
            (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255)) w713911)]
        exact key

end w027093

end w947660

end
