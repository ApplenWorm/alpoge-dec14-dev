import Mathlib
import R.M25534
import R.M30114
import R.M61719
import R.M29553
import R.M84508
import R.M78985
import R.M91027
import R.M49707
import R.M56247
import R.M05604
import R.M23342
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M01475
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

noncomputable abbrev w164210 (T : w933046.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.w011900 (w947660.w719513 T.base K f)

theorem w422291 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData) (w618255 : j < E'.length)
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary) :
    E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap (w164210 T K f) := by
  have hj' : j < (T.v288993 K f).boundary.length := by
    have h := congrArg List.length w967991
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, w618255⟩ = (T.v288993 K f).boundary.get ⟨j, hj'⟩ :=
    w249057 E' (T.v288993 K f).boundary j w967991 w618255 hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (w164210 T K f)) T.boundary).length),
      (List.map (fun D => D.comap (w164210 T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (w164210 T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure w681561 : Prop where
  w998167 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.v288993 K f).scheme.IdealSheafData) (m : ℕ),
      w185976 ((T.v288993 K f).w430183 E').ideal m =
        (w164210 T K f) ⁻¹' w185976 T.ideal m
  w741900 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (w164210 T K f)
  surjective_proj :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (w164210 T K f)
  w600406 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.v288993 K f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (w618255 : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary →
        ((T.v288993 K f).w430183 E').v225906 →
        w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 =
          (w027093.w411115 T j hj).comap (w164210 T K f)

structure w119933 (n : ℕ) (L : w015599.{u}) (j : ℕ) : Prop where
  w986965 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData)
      (w564960 : w933046.w189128 (T.v288993 K f).boundary E')
      (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
      (hV' : ((T.v288993 K f).w430183 E').v225906)
      (w394587 : ((T.v288993 K f).w430183 E').dim ≤ n)
      (w561346 : ((T.v288993 K f).w430183 E').w498137)
      (w779099 : ((T.v288993 K f).w430183 E').w634298 hV'.w921582)
      (w618255 : j < E'.length)
      (w982125 : (w185976 ((T.v288993 K f).w430183 E').ideal T.mult).Nonempty)
      (w880133 : w027093.w411115 T j hj = ⊤)
      (w334739 : w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 = ⊤),
      w095652
        (w027093.w042161 T j hj (w027093.w411859 T)
          (w027093.w207566 T) (T.v288993 K f).scheme (w164210 T K f)
          (E'.get ⟨j, w618255⟩) (w422291 T j hj K f E' w618255 w967991))
        (L (w027093.w838976 ((T.v288993 K f).w430183 E') j w618255)).tow129261
        (L (w027093.w838976 T j hj)).tow129261
  w544941 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
      (w284066 : (w185976 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData)
      (w564960 : w933046.w189128 (T.v288993 K f).boundary E')
      (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
      (hV' : ((T.v288993 K f).w430183 E').v225906)
      (w394587 : ((T.v288993 K f).w430183 E').dim ≤ n)
      (w561346 : ((T.v288993 K f).w430183 E').w498137)
      (w779099 : ((T.v288993 K f).w430183 E').w634298 hV'.w921582)
      (w618255 : j < E'.length)
      (w982125 : (w185976 ((T.v288993 K f).w430183 E').ideal T.mult).Nonempty)
      (w880133 : w027093.w411115 T j hj ≠ ⊤)
      (w334739 : w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 =
        (w027093.w411115 T j hj).comap (w164210 T K f)),
      w095652
        (w027093.w042161 T j hj (w027093.w006557 T j hj)
          (w027093.w969189 T j hj) (T.v288993 K f).scheme
          (w164210 T K f) (E'.get ⟨j, w618255⟩)
          (w422291 T j hj K f E' w618255 w967991))
        (L (w027093.w410139 ((T.v288993 K f).w430183 E') j w618255)).tow129261
        (L (w027093.w410139 T j hj)).tow129261

theorem w802972 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w191115 : w681561.{u}) (n : ℕ)
    (L : w015599.{u}) (j : ℕ) (w800715 : w119933 n L j)
    (w982594 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      w185976 T.ideal T.mult ≠ ∅ → w027093.w057400 hres L j T hV hj)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (w634891 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (w550553 : w933046.w189128 (T.v288993 K f).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (w005108 : ((T.v288993 K f).w430183 E').dim ≤ n)
    (w494166 : ((T.v288993 K f).w430183 E').w498137)
    (w586251 : ((T.v288993 K f).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length) :
    w095652 (w164210 T K f)
      (((w605563 hres).w645358 L j ((T.v288993 K f).w430183 E')).tow129261)
      (((w605563 hres).w645358 L j T).tow129261) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    w027093.w298381 T hV
  have w484157 : AlgebraicGeometry.IsNoetherian ((T.v288993 K f).w430183 E').scheme :=
    w027093.w298381 _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.v288993 K f).scheme := w484157
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.w011900 (w719513 T.base K f)) := w484157
  have : AlgebraicGeometry.Flat (w164210 T K f) := w191115.w741900 T K f
  have : AlgebraicGeometry.Flat
      (show (T.v288993 K f).scheme ⟶ T.scheme from w164210 T K f) :=
    w191115.w741900 T K f
  have : AlgebraicGeometry.Flat
      (show ((T.v288993 K f).w430183 E').scheme ⟶ T.scheme from
        w164210 T K f) := w191115.w741900 T K f
  have w161441 : AlgebraicGeometry.Surjective (w164210 T K f) :=
    w191115.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.v288993 K f).scheme ⟶ T.scheme from w164210 T K f) :=
    w191115.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.v288993 K f).w430183 E').scheme ⟶ T.scheme from
        w164210 T K f) := w191115.surjective_proj T K f
  have w098827 : ((T.v288993 K f).w430183 E').mult = T.mult := by
    rw [w933046.w754767, w933046.w445371]
  have w496197 : w185976 ((T.v288993 K f).w430183 E').ideal T.mult =
      (w164210 T K f) ⁻¹' w185976 T.ideal T.mult :=
    w191115.w998167 T hV K f E' T.mult
  by_cases hcs : w185976 T.ideal T.mult = ∅
  · have w302877 : w185976 ((T.v288993 K f).w430183 E').ideal
        ((T.v288993 K f).w430183 E').mult = ∅ := by
      rw [w098827, w496197, hcs]
      exact Set.preimage_empty
    exact w095652.w991559 _ _ _
      (w527343 hres n L j _ hV' w005108 w494166 w586251 w618255 w302877)
      (w527343 hres n L j T hV hdim hO w634891 hj hcs)
  · have w405342 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have w576710 : (w185976 ((T.v288993 K f).w430183 E').ideal T.mult).Nonempty := by
      rw [w496197]
      exact w405342.preimage w161441.surj
    have hcs' : w185976 ((T.v288993 K f).w430183 E').ideal
        ((T.v288993 K f).w430183 E').mult ≠ ∅ := by
      rw [w098827]
      exact Set.nonempty_iff_ne_empty.1 w576710
    have hpre : w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 =
        (w027093.w411115 T j hj).comap (w164210 T K f) :=
      w191115.w600406 T hV K f E' w550553 j hj w618255 w967991 hV'
    rw [w131387 hres L j ((T.v288993 K f).w430183 E'),
      w131387 hres L j T]
    rcases w027093.w714426 hres w828552 L j T hV hj hO w634891 hcs with
      ⟨w512847, hpr, w724919, heq⟩ | ⟨w512847, hb, hpr, w724919, heq⟩
    · have hZ' : w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 = ⊤ := by
        rw [hpre, w512847]
        simp
        rfl
      rcases w027093.w714426 hres w828552 L j ((T.v288993 K f).w430183 E')
          hV' w618255 w494166 w586251 hcs' with ⟨-, w582792, w399803, heq2⟩ | ⟨hZ2, -⟩
      · have w807491 := w800715.w986965 T hV hdim hO w634891 hj w405342 K f E' w550553
          w967991 hV' w005108 w494166 w586251 w618255 w576710 w512847 hZ'
        have w177921 := w095652.w673309
          (w027093.w042161 T j hj (w027093.w411859 T)
            (w027093.w207566 T) (T.v288993 K f).scheme
            (w164210 T K f) (E'.get ⟨j, w618255⟩)
            (w422291 T j hj K f E' w618255 w967991))
          (L (w027093.w838976 ((T.v288993 K f).w430183 E') j w618255))
          (L (w027093.w838976 T j hj)) w807491
        rw [heq w724919, heq2 w399803, w389887.w053695,
          w389887.w053695]
        exact w828552.w205893 T.scheme (T.v288993 K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, w618255⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι
          (w164210 T K f)
          (w027093.w042161 T j hj (w027093.w411859 T)
            (w027093.w207566 T) (T.v288993 K f).scheme
            (w164210 T K f) (E'.get ⟨j, w618255⟩)
            (w422291 T j hj K f E' w618255 w967991))
          ((w027093.w366125 hbc T j hj (w027093.w411859 T)
            (w027093.w207566 T) (T.v288993 K f).scheme
            (w164210 T K f) (E'.get ⟨j, w618255⟩)
            (w422291 T j hj K f E' w618255 w967991)).flip)
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          (w519411.w673309
            (L (w027093.w838976 ((T.v288993 K f).w430183 E') j w618255))).tow389887
          hpr w582792 w177921
      · exact absurd hZ' hZ2
    · have hZ' : w027093.w411115 ((T.v288993 K f).w430183 E') j w618255 ≠ ⊤ := by
        rw [hpre]
        exact w027093.w359671 hbc (w164210 T K f)
          (w027093.w411115 T j hj) w512847
      rcases w027093.w714426 hres w828552 L j ((T.v288993 K f).w430183 E')
          hV' w618255 w494166 w586251 hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, w582792, w399803, heq2⟩
      · exact absurd hZ2 hZ'
      · have w807491 := w800715.w544941 T hV hdim hO w634891 hj w405342 K f E' w550553
          w967991 hV' w005108 w494166 w586251 w618255 w576710 w512847 hpre
        have w177921 := w095652.w673309
          (w027093.w042161 T j hj (w027093.w006557 T j hj)
            (w027093.w969189 T j hj) (T.v288993 K f).scheme
            (w164210 T K f) (E'.get ⟨j, w618255⟩)
            (w422291 T j hj K f E' w618255 w967991))
          (L (w027093.w410139 ((T.v288993 K f).w430183 E') j w618255))
          (L (w027093.w410139 T j hj)) w807491
        have key : w095652 (w164210 T K f)
            (w027093.w663906 hres w901071
              ((T.v288993 K f).w430183 E') j w618255
              (w027093.w006557 ((T.v288993 K f).w430183 E') j w618255)
              (w027093.w969189 ((T.v288993 K f).w430183 E') j w618255)
              (L (w027093.w410139 ((T.v288993 K f).w430183 E') j w618255))
              w582792).v751272
            (w027093.w663906 hres w901071 T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj)
              (L (w027093.w410139 T j hj)) hpr).v751272 :=
          w828552.w205893 T.scheme (T.v288993 K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, w618255⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, w618255⟩).subschemeι
            (w164210 T K f)
            (w027093.w042161 T j hj (w027093.w006557 T j hj)
              (w027093.w969189 T j hj) (T.v288993 K f).scheme
              (w164210 T K f) (E'.get ⟨j, w618255⟩)
              (w422291 T j hj K f E' w618255 w967991))
            ((w027093.w366125 hbc T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj)
              (T.v288993 K f).scheme (w164210 T K f) (E'.get ⟨j, w618255⟩)
              (w422291 T j hj K f E' w618255 w967991)).flip)
            (w519411.w673309 (L (w027093.w410139 T j hj))).tow389887
            (w519411.w673309
              (L (w027093.w410139 ((T.v288993 K f).w430183 E') j
                w618255))).tow389887
            hpr w582792 w177921
        have hb2' : w718279 (𝟙 ((T.v288993 K f).w430183 E').scheme)
            (w027093.w411115 ((T.v288993 K f).w430183 E') j w618255) := hb2
        rw [hpre] at hb2'
        rw [heq w724919, heq2 w399803, w389887.w053695,
          w389887.w053695,
          w389887.w874011 hpre hb2 hb2'
            (w027093.w663906 hres w901071
              ((T.v288993 K f).w430183 E') j w618255
              (w027093.w006557 ((T.v288993 K f).w430183 E') j w618255)
              (w027093.w969189 ((T.v288993 K f).w430183 E') j w618255)
              (L (w027093.w410139 ((T.v288993 K f).w430183 E') j w618255)) w582792)]
        exact key.w705578 (w027093.w411115 T j hj) hb hb2'

theorem w903822 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w191115 : w681561.{u}) (n : ℕ)
    (L : w015599.{u}) (j : ℕ) (w800715 : w119933 n L j)
    (w353262 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      w185976 T.ideal T.mult ≠ ∅ → w027093.w057400 hres L j T hV hj)
    (w860335 : ∀ (T : w933046.{u}) (hV : T.v225906), T.dim ≤ n → T.w498137 →
      T.w634298 hV.w921582 → j < T.boundary.length →
      ∀ i, i < ((w605563 hres).w645358 L j T).length →
        ((((w605563 hres).w645358 L j T).center i).support.carrier).Nonempty)
    (w745163 : ∀ (Y : Scheme.{u}) (s : w129261 Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.w284677.v472058 s)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (w634891 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (w550553 : w933046.w189128 (T.v288993 K f).boundary E')
    (w967991 : List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary)
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (w005108 : ((T.v288993 K f).w430183 E').dim ≤ n)
    (w494166 : ((T.v288993 K f).w430183 E').w498137)
    (w586251 : ((T.v288993 K f).w430183 E').w634298 hV'.w921582)
    (w618255 : j < E'.length) :
    w543961 (w164210 T K f)
      (((w605563 hres).w645358 L j ((T.v288993 K f).w430183 E')).tow129261)
      (((w605563 hres).w645358 L j T).tow129261) := by
  have hstrict := w802972 hres w828552 hbc w191115 n L j w800715 w353262
    T hV hdim hO w634891 hj K f E' w550553 w967991 hV' w005108 w494166 w586251 w618255
  refine hstrict.w460277.v230986 ?_
  refine w745163 _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.w618865 _).mp
    (w860335 ((T.v288993 K f).w430183 E') hV' w005108 w494166 w586251 w618255 i hi)

end w947660
