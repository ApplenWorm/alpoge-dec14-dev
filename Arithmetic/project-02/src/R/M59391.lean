import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M64734
import R.M40628
import R.M91027
import R.M49707
import R.M56247
import R.M32825
import R.M05604
import R.M23342
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w027093

def w324093 (n : ℕ) (L : w015599.{u}) : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.v288993 K f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 K f).boundary E' →
      ((T.v288993 K f).w430183 E').v225906 →
      ((T.v288993 K f).w430183 E').dim < n →
      w095652 (w164210 T K f)
        (L ((T.v288993 K f).w430183 E')).tow129261 (L T).tow129261

def w690872 (n : ℕ) (L : w015599.{u}) : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        w933046.w189128 (T.w140027 Y q h).boundary E' →
        ((T.w140027 Y q h).w430183 E').v225906 →
        ((T.w140027 Y q h).w430183 E').dim < n →
        w095652 h
          (L ((T.w140027 Y q h).w430183 E')).tow129261 (L T).tow129261

theorem w541833 (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) : w324093 n L :=
  hL.w921036

theorem w980657 (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) : w690872 n L :=
  hL.w534293

private theorem w278006 (L : w015599.{u}) {A B : w933046.{u}} (h : A = B) :
    HEq (L A).tow129261 (L B).tow129261 := by
  cases h; rfl

structure w786817 : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  w861453 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (w164210 T K f) ≠ ⊤
  w961940 :
    ∀ (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData)
      (w618255 : j < E'.length)
      (hD : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap (w164210 T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.v288993 K f).scheme.IdealSheafData)
      (w384364 : List (T.v288993 K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (w164210 T K f))
      (w800076 : w933046.w189128
        (List.take (E'.length - 1) (w384364.eraseIdx j))
        (List.map (fun D => D.comap (w164210 T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((w053637 T j hj I₀ E₀).v288993 K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, w618255⟩).subscheme ⟶ ((w053637 T j hj I₀ E₀).v288993 K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        w933046.w189128 ((w053637 T j hj I₀ E₀).v288993 K f).boundary E'' ∧
        e ≫ w164210 (w053637 T j hj I₀ E₀) K f =
          w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
            (E'.get ⟨j, w618255⟩) hD ∧
        e ≫ (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w011900 =
          (E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900 ∧
        w933046.w189128
          (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
            (List.take (E'.length - 1) (w384364.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.v288993 K f).subst (E'.get ⟨j, w618255⟩).subscheme
              ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
              (I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
                (List.take (E'.length - 1) (w384364.eraseIdx j)))).v225906 →
          (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').v225906) ∧
        (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').dim =
          ((T.v288993 K f).subst (E'.get ⟨j, w618255⟩).subscheme
              ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900)
              (I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
                (List.take (E'.length - 1) (w384364.eraseIdx j)))).dim
  w903285 :
    ∀ (T : w933046.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.v288993 K f).scheme.IdealSheafData),
      w411859 ((T.v288993 K f).w430183 E') =
        (w411859 T).comap (w164210 T K f)
  w235240 :
    ∀ (T : w933046.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary →
      j < E'.length →
      w933046.w189128
        (List.take (E'.length - 1)
          ((w207566 ((T.v288993 K f).w430183 E')).eraseIdx j))
        (List.map (fun D => D.comap (w164210 T K f))
          (List.take (T.boundary.length - 1) ((w207566 T).eraseIdx j)))
  w074257 :
    ∀ (T : w933046.{u}), T.v225906 → T.w498137 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData),
        w933046.w189128 (T.v288993 K f).boundary E' →
        ∀ (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary →
          ((T.v288993 K f).w430183 E').v225906 →
          w411115 ((T.v288993 K f).w430183 E') j w618255 =
            (w411115 T j hj).comap (w164210 T K f) →
          w006557 ((T.v288993 K f).w430183 E') j w618255 =
            (w006557 T j hj).comap (w164210 T K f)
  w237588 :
    ∀ (T : w933046.{u}), T.v225906 → T.w498137 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.v288993 K f).scheme.IdealSheafData),
        w933046.w189128 (T.v288993 K f).boundary E' →
        ∀ (w618255 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.v288993 K f).boundary →
          ((T.v288993 K f).w430183 E').v225906 →
          w411115 ((T.v288993 K f).w430183 E') j w618255 =
            (w411115 T j hj).comap (w164210 T K f) →
          w933046.w189128
            (List.take (E'.length - 1)
              ((w969189 ((T.v288993 K f).w430183 E') j w618255).eraseIdx j))
            (List.map (fun D => D.comap (w164210 T K f))
              (List.take (T.boundary.length - 1) ((w969189 T j hj).eraseIdx j)))

private theorem w927509 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w798781 : w786817.{u}) (n : ℕ) (L : w015599.{u})
    (hfe : w324093 n L) (w387345 : w690872 n L) (j : ℕ)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (w185976 T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.v288993 K f).scheme.IdealSheafData)
    (hV' : ((T.v288993 K f).w430183 E').v225906)
    (w005108 : ((T.v288993 K f).w430183 E').dim ≤ n)
    (w618255 : j < E'.length)
    (hcs' : (w185976 ((T.v288993 K f).w430183 E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap (w164210 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.v288993 K f).scheme.IdealSheafData)
    (w384364 : List (T.v288993 K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (w164210 T K f))
    (hE : w933046.w189128 (List.take (E'.length - 1) (w384364.eraseIdx j))
      (List.map (fun D => D.comap (w164210 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (w674706 : (w053637 T j hj I₀ E₀).v225906)
    (w651042 : (w053637 ((T.v288993 K f).w430183 E') j w618255 I₀' w384364).v225906) :
    w095652
      (w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
        (E'.get ⟨j, w618255⟩) hD)
      (L (w053637 ((T.v288993 K f).w430183 E') j w618255 I₀' w384364)).tow129261
      (L (w053637 T j hj I₀ E₀)).tow129261 := by
  obtain ⟨E'', e, w366273, w076992, ha, hb, hc, w199767, w654133, hfd⟩ :=
    w798781.w961940 T j hj K f E' w618255 hD I₀ E₀ I₀' w384364 hI hE
  have w940844 : (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').v225906 := w654133 w651042
  have w588167 : (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (w828552.w206568 ((T.v288993 K f).w430183 E') hV' hcs' j w618255 I₀' w384364)
      w005108
  have w358631 : (w053637 T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (w828552.w206568 T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (w053637 T j hj I₀ E₀) w674706 w358631 K f E'' ha w940844 w588167
  have hsq : w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
        (E'.get ⟨j, w618255⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ w164210 T K f :=
    w770502 (w164210 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD
  have w759487 : (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι := by
    have w456038 := w798781.comap_comap _ _ _ e
      (w164210 (w053637 T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have w475049 := congrArg
      (fun (φ : (E'.get ⟨j, w618255⟩).subscheme ⟶ (w053637 T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have w303567 := w798781.comap_comap _ _ _
      (w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
        (E'.get ⟨j, w618255⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have w824431 := congrArg
      (fun (φ : (E'.get ⟨j, w618255⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have w353047 := w798781.comap_comap _ _ _ (E'.get ⟨j, w618255⟩).subschemeι
      (w164210 T K f) I₀
    have w629055 := congrArg
      (fun (I : (T.v288993 K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, w618255⟩).subschemeι) hI
    exact w456038.trans (w475049.trans (w303567.trans (w824431.trans (w353047.symm.trans w629055.symm))))
  have w629714 : ((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
        (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j)))
      = w053637 ((T.v288993 K f).w430183 E') j w618255 I₀' w384364 :=
    congrArg (fun I => (T.v288993 K f).subst (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) I
        (List.map (fun (D : (T.v288993 K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j)))) w759487
  have hbe : w933046.w189128
      ((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
        (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
        (List.take (E'.length - 1) (w384364.eraseIdx j))) := w199767.symm
  have hva : (((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
        (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j)))).v225906 := by
    rw [w629714]; exact w651042
  have w223204 : (((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
        (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j)))).dim < n := by
    rw [w629714]
    exact lt_of_lt_of_le
      (w828552.w206568 ((T.v288993 K f).w430183 E') hV' hcs' j w618255 I₀' w384364)
      w005108
  have h2 := @w387345 (((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'') w940844 w588167
      (E'.get ⟨j, w618255⟩).subscheme
      ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e w366273 w076992 hc
      (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
        (List.take (E'.length - 1) (w384364.eraseIdx j))) hbe hva w223204
  have h4 : w095652
      (w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
        (E'.get ⟨j, w618255⟩) hD)
      (L (((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
          (E'.get ⟨j, w618255⟩).subscheme
          ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).w430183
          (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
            (List.take (E'.length - 1) (w384364.eraseIdx j))))).tow129261
      (L (w053637 T j hj I₀ E₀)).tow129261 := by
    rw [← hb]
    exact h2.comp h1
  have w649543 : (L (((((w053637 T j hj I₀ E₀).v288993 K f).w430183 E'').w140027
        (E'.get ⟨j, w618255⟩).subscheme
        ((E'.get ⟨j, w618255⟩).subschemeι ≫ (T.v288993 K f).w011900) e).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j))))).tow129261
      = (L (w053637 ((T.v288993 K f).w430183 E') j w618255 I₀' w384364)).tow129261 :=
    eq_of_heq (w278006 L w629714)
  exact (congrArg (fun t : w129261 (E'.get ⟨j, w618255⟩).subscheme =>
      w095652
        (w042161 T j hj I₀ E₀ (T.v288993 K f).scheme (w164210 T K f)
          (E'.get ⟨j, w618255⟩) hD) t (L (w053637 T j hj I₀ E₀)).tow129261) w649543).mp h4

theorem w892265 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (w798781 : w786817.{u}) (n : ℕ) (L : w015599.{u})
    (hfe : w324093 n L) (w387345 : w690872 n L) (j : ℕ) :
    w119933 n L j := by
  constructor
  · intro T hV hdim hO w634891 hj hcs K w956050 instC f E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs'
      w512847 hZ'
    exact w927509 hres w828552 w798781 n L hfe w387345 j T hV hdim hj hcs K f E' hV' w005108
      w618255 hcs' (w422291 T j hj K f E' w618255 w967991)
      (w411859 T) (w207566 T)
      (w411859 ((T.v288993 K f).w430183 E'))
      (w207566 ((T.v288993 K f).w430183 E'))
      (w798781.w903285 T K f E')
      (w798781.w235240 T j hj K f E' w550553 w967991 w618255)
      (w828552.w817081 T hV hO w634891 j hj w512847)
      (w828552.w817081 ((T.v288993 K f).w430183 E') hV' w494166 w586251 j w618255 hZ')
  · intro T hV hdim hO w634891 hj hcs K w956050 instC f E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs'
      w512847 hZ'
    have hZ2 : w411115 ((T.v288993 K f).w430183 E') j w618255 ≠ ⊤ := by
      rw [hZ']
      exact w798781.w861453 T K f (w411115 T j hj) w512847
    exact w927509 hres w828552 w798781 n L hfe w387345 j T hV hdim hj hcs K f E' hV' w005108
      w618255 hcs' (w422291 T j hj K f E' w618255 w967991)
      (w006557 T j hj) (w969189 T j hj)
      (w006557 ((T.v288993 K f).w430183 E') j w618255)
      (w969189 ((T.v288993 K f).w430183 E') j w618255)
      (w798781.w074257 T hV hO j hj K f E' w550553 w618255 w967991 hV' hZ')
      (w798781.w237588 T hV hO j hj K f E' w550553 w618255 w967991 hV' hZ')
      (w828552.w550687 T hV hO w634891 j hj w512847)
      (w828552.w550687 ((T.v288993 K f).w430183 E') hV' w494166 w586251 j w618255 hZ2)

theorem w118650
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w191115 : w681561.{u})
    (w798781 : w786817.{u}) (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ)
    (w353262 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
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
      (((w605563 hres).w645358 L j T).tow129261) :=
  w802972 hres w828552 hbc w191115 n L j
    (w892265 hres w828552 w798781 n L
      (w541833 n L O hL)
      (w980657 n L O hL) j)
    w353262 T hV hdim hO w634891 hj K f E' w550553 w967991 hV' w005108 w494166 w586251 w618255

theorem w124186
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w191115 : w681561.{u})
    (w798781 : w786817.{u}) (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ)
    (w353262 : ∀ (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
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
    w543961 (w164210 T K f)
      (((w605563 hres).w645358 L j ((T.v288993 K f).w430183 E')).tow129261)
      (((w605563 hres).w645358 L j T).tow129261) :=
  w903822 hres w828552 hbc w191115 n L j
    (w892265 hres w828552 w798781 n L
      (w541833 n L O hL)
      (w980657 n L O hL) j)
    w353262
    (fun S hS w317364 w538962 w868476 w839087 i hi =>
      w900228 hres w828552 n L O hL j S hS w317364 w538962 w868476 w839087 i hi)
    (fun _Y s hs => w129261.w006192 s hs)
    T hV hdim hO w634891 hj K f E' w550553 w967991 hV' w005108 w494166 w586251 w618255

end w027093

end w947660
