import Mathlib
import R.M25534
import R.M29553
import R.M91027
import R.M49707
import R.M56247
import R.M05604
import R.M23342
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

namespace w027093

structure w397748 : Prop where
  w414814 :
    ∀ (T : w933046.{u}) (_hV : T.v225906) (w119559 : T.w498137) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (w411115 T j hj).comap h = ⊤ →
      (w006557 T j hj).comap h = (w411859 T).comap h
  w116050 :
    ∀ (T : w933046.{u}) (_hV : T.v225906) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (w411115 T j hj).comap h = ⊤ →
      w933046.w189128
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j)))

structure w907867 (hres : w818840.{u})
    (L : w015599.{u}) (j : ℕ) : Prop where
  w329062 :
    ∀ (T : w933046.{u}) (_hV : T.v225906) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.w140027 Y q h).w430183 E').v225906 →
        (w185976 T.ideal T.mult).Nonempty →
        w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ →
        ∀ (B' : w129261 Y), B'.length = 0 →
          w543961 h B' (((w605563 hres).w645358 L j T).tow129261)
  w523374 :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : w129261 X') (B : w129261 X),
      B'.length = 0 → B.length = 0 → w543961 φ B' B
  w833448 :
    ∀ (A B : w933046.{u}) (φ : A.scheme ⟶ B.scheme) (w975141 : A.v623521) (w131807 : B.v623521),
      w543961 φ w975141.tow129261 w131807.tow129261 →
      w543961 φ (w519411.w673309 w975141).tow389887.v751272
        (w519411.w673309 w131807).tow389887.v751272

structure w552164 (n : ℕ) (L : w015599.{u}) (j : ℕ) : Prop where
  w613571 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (w899109 : (w411115 T j hj).comap h = ⊤)
      (w334739 : w411115 ((T.w140027 Y q h).w430183 E') j w618255 = ⊤),
      w543961
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
        (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
        (L (w410139 T j hj)).tow129261
  w546488 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      w543961
        (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
          (w060630 T j hj Y q h E' w618255 w967991))
        (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
        (L (w838976 T j hj)).tow129261
  w561070 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (w899109 : (w411115 T j hj).comap h ≠ ⊤)
      (w334739 : w411115 ((T.w140027 Y q h).w430183 E') j w618255 =
        (w411115 T j hj).comap h),
      w543961
        (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
          (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
        (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255)).tow129261
        (L (w410139 T j hj)).tow129261

theorem w181447 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w294255.{u}) (w827350 : w100059.{u}) (n : ℕ) (L : w015599.{u})
    (j : ℕ) (w450383 : w907867 hres L j)
    (w800715 : w552164 n L j)
    (w353262 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w057400 hres L j T hV hj)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (w634891 : T.w634298 hV.w921582) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.w011900 = q) (E' : List Y.IdealSheafData)
    (w550553 : w933046.w189128 (T.w140027 Y q h).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.w140027 Y q h).boundary)
    (hV' : ((T.w140027 Y q h).w430183 E').v225906)
    (w005108 : ((T.w140027 Y q h).w430183 E').dim ≤ n)
    (w494166 : ((T.w140027 Y q h).w430183 E').w498137)
    (w586251 : ((T.w140027 Y q h).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length) :
    w543961 h
      (((w605563 hres).w645358 L j
        ((T.w140027 Y q h).w430183 E')).tow129261)
      (((w605563 hres).w645358 L j T).tow129261) := by
  classical
  have w098827 : ((T.w140027 Y q h).w430183 E').mult = T.mult := rfl
  by_cases hcs : (w185976 T.ideal T.mult).Nonempty
  · by_cases hcs' : (w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult).Nonempty
    · have w025614 : w411115 ((T.w140027 Y q h).w430183 E') j w618255
          = (w411115 T j hj).comap h :=
        hbc.w457346 T hV Y q h hq E' w550553 j hj w618255 w967991 hV'
      have w724509 : AlgebraicGeometry.IsNoetherian T.scheme := w298381 T hV
      have w840588 : AlgebraicGeometry.IsNoetherian Y :=
        w298381 ((T.w140027 Y q h).w430183 E') hV'
      have w204030 : AlgebraicGeometry.Flat h := w827350.w036035 T.scheme Y h inferInstance
      rw [w131387 hres L j T,
        w131387 hres L j ((T.w140027 Y q h).w430183 E')]
      rcases w353262 T hV hj hdim hO w634891 hcs with ⟨w512847, hpr, w062960, heq⟩ | ⟨w512847, hb, hpr, w062960, heq⟩
      · rcases w353262 ((T.w140027 Y q h).w430183 E') hV' w618255 w005108 w494166 w586251 hcs' with
          ⟨hZ', w713911, w342583, heq'⟩ | ⟨hZ', hb', w713911, w342583, heq'⟩
        · rw [heq, heq', w389887.w053695,
            w389887.w053695]
          exact w828552.w581857 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, w618255⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
            (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
              (w060630 T j hj Y q h E' w618255 w967991))
            ((w366125 hbc T j hj (w411859 T) (w207566 T) Y h
              (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991)).flip)
            (w519411.w673309 (L (w838976 T j hj))).tow389887
            (w519411.w673309
              (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255))).tow389887
            hpr w713911
            (w450383.w833448
              (w838976 ((T.w140027 Y q h).w430183 E') j w618255) (w838976 T j hj)
              (w042161 T j hj (w411859 T) (w207566 T) Y h (E'.get ⟨j, w618255⟩)
                (w060630 T j hj Y q h E' w618255 w967991))
              (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255))
              (L (w838976 T j hj))
              (w800715.w546488 T hV hdim hO w634891 hj hcs Y q h hq E' w550553 w967991 hV'
                w005108 w494166 w586251 w618255 hcs' w512847 hZ'))
        · refine absurd ?_ hZ'
          rw [w025614, w512847]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases w353262 ((T.w140027 Y q h).w430183 E') hV' w618255 w005108 w494166 w586251 hcs' with
          ⟨hZ', w713911, w342583, heq'⟩ | ⟨hZ', hb', w713911, w342583, heq'⟩
        · have htop : (w411115 T j hj).comap h = ⊤ := w025614.symm.trans hZ'
          rw [heq, heq', w389887.w053695,
            w389887.w053695]
          refine w543961.w259422 ?_ (w411115 T j hj) hb htop
          exact w828552.w581857 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, w618255⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
            (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
              (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
            ((w366125 hbc T j hj (w006557 T j hj) (w969189 T j hj)
              Y h (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991)).flip)
            (w519411.w673309 (L (w410139 T j hj))).tow389887
            (w519411.w673309
              (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255))).tow389887
            hpr w713911
            (w450383.w833448
              (w838976 ((T.w140027 Y q h).w430183 E') j w618255) (w410139 T j hj)
              (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
                (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
              (L (w838976 ((T.w140027 Y q h).w430183 E') j w618255))
              (L (w410139 T j hj))
              (w800715.w613571 T hV hdim hO w634891 hj hcs Y q h hq E' w550553 w967991 hV'
                w005108 w494166 w586251 w618255 hcs' w512847 htop hZ'))
        · have w713276 : (w411115 T j hj).comap h ≠ ⊤ := fun hcc => hZ' (w025614.trans hcc)
          have w917417 : w718279 (𝟙 Y) ((w411115 T j hj).comap h) :=
            w693892 hres w828552 j T Y q h E' hV' hj w618255 w025614
          rw [heq, heq', w389887.w053695,
            w389887.w053695,
            w389887.w874011 w025614 hb' w917417]
          refine w543961.w705578 ?_ (w411115 T j hj) hb w917417 w713276
          exact w828552.w581857 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, w618255⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι h
            (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
              (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
            ((w366125 hbc T j hj (w006557 T j hj) (w969189 T j hj)
              Y h (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991)).flip)
            (w519411.w673309 (L (w410139 T j hj))).tow389887
            (w519411.w673309
              (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255))).tow389887
            hpr w713911
            (w450383.w833448
              (w410139 ((T.w140027 Y q h).w430183 E') j w618255) (w410139 T j hj)
              (w042161 T j hj (w006557 T j hj) (w969189 T j hj) Y h
                (E'.get ⟨j, w618255⟩) (w060630 T j hj Y q h E' w618255 w967991))
              (L (w410139 ((T.w140027 Y q h).w430183 E') j w618255))
              (L (w410139 T j hj))
              (w800715.w561070 T hV hdim hO w634891 hj hcs Y q h hq E' w550553 w967991 hV'
                w005108 w494166 w586251 w618255 hcs' w512847 w713276 w025614))
    · have hempty : w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((w605563 hres).w645358 L j
          ((T.w140027 Y q h).w430183 E')).tow129261).length = 0 := by
        refine w527343 hres n L j _ hV' w005108 w494166 w586251 w618255 ?_
        rw [w098827]
        exact hempty
      exact w450383.w329062 T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : w185976 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have w684155 : w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ := by
      rw [w888245 hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((w605563 hres).w645358 L j T).tow129261).length = 0 :=
      w527343 hres n L j T hV hdim hO w634891 hj hempty
    have hlen' : (((w605563 hres).w645358 L j
        ((T.w140027 Y q h).w430183 E')).tow129261).length = 0 := by
      refine w527343 hres n L j _ hV' w005108 w494166 w586251 w618255 ?_
      rw [w098827]
      exact w684155
    exact w450383.w523374 T.scheme Y h _ _ hlen' hlen

end w027093

end w947660

end
