import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M91027
import R.M49707
import R.M56247
import R.M05604
import R.M17065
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

theorem w353877
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w800729 : w027093.w041423.{u})
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (w353262 : ∀ (j : ℕ) (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w027093.w057400 hres L j T hV hj)
    (T : w933046.{u}) (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (w634891 : T.w634298 hV.w921582) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (w550553 : w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.w430183 L₁).v225906) (hV₂ : (T.w430183 L₂).v225906) :
    w095652 (𝟙 T.scheme)
      (((w605563 hres).w645358 L j₂ (T.w430183 L₂)).tow129261)
      (((w605563 hres).w645358 L j₁ (T.w430183 L₁)).tow129261) := by
  classical
  by_cases hcs : (w185976 T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      w027093.w298381 T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.w430183 L₁).scheme :=
      w027093.w298381 _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.w430183 L₂).scheme :=
      w027093.w298381 _ hV₂
    have w947021 : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have w213038 : j₁ < (T.w430183 L₁).boundary.length := hj₁
    have w066055 : j₂ < (T.w430183 L₂).boundary.length := hj₂
    have hpre : w027093.w411115 (T.w430183 L₁) j₁ w213038 =
        w027093.w411115 (T.w430183 L₂) j₂ w066055 :=
      w027093.w815311 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := w353262 j₁ (T.w430183 L₁) hV₁ w213038 hdim hO w634891 hcs
    have hs₂ : _ ∨ _ := w353262 j₂ (T.w430183 L₂) hV₂ w066055 hdim hO w634891 hcs
    simp only [w131387]
    rcases hs₁ with ⟨w641926, w668570, w218903, he₁⟩ | ⟨w641926, hb₁, w668570, w218903, he₁⟩
    · rcases hs₂ with ⟨w369588, w658671, w542846, he₂⟩ | ⟨w369588, hb₂, w658671, w542846, he₂⟩
      · have w424931 : w095652 (𝟙 T.scheme)
            (w027093.w663906 hres w901071 (T.w430183 L₂) j₂ w066055
              (w027093.w411859 (T.w430183 L₂))
              (w027093.w207566 (T.w430183 L₂))
              (L (w027093.w838976 (T.w430183 L₂) j₂ w066055)) w658671).v751272
            (w027093.w663906 hres w901071 (T.w430183 L₁) j₁ w213038
              (w027093.w411859 (T.w430183 L₁))
              (w027093.w207566 (T.w430183 L₁))
              (L (w027093.w838976 (T.w430183 L₁) j₁ w213038)) w668570).v751272 :=
          w828552.w205893 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((w027093.w366125 hbc (T.w430183 L₁) j₁ w213038
              (w027093.w411859 (T.w430183 L₁))
              (w027093.w207566 (T.w430183 L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ w668570 w658671
            (w095652.w673309
              (A := w027093.w838976 (T.w430183 L₂) j₂ w066055)
              (B := w027093.w838976 (T.w430183 L₁) j₁ w213038) _ _ _
              (w027093.w504686 hres w828552 n L O hL hbc w800729
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq w550553 hV₁ hdim hO w634891 hcs hV₂ hdim hO w634891 hcs w641926))
        rw [he₁, he₂]
        simp only [w389887.w053695]
        exact w424931
      · exact absurd (hpre.symm.trans w641926) w369588
    · rcases hs₂ with ⟨w369588, w658671, w542846, he₂⟩ | ⟨w369588, hb₂, w658671, w542846, he₂⟩
      · exact absurd (hpre.trans w369588) w641926
      · have hcomap : (w027093.w411115 (T.w430183 L₁) j₁ w213038).comap
            (𝟙 (T.w430183 L₁).scheme) =
            w027093.w411115 (T.w430183 L₁) j₁ w213038 := by
          rw [Scheme.IdealSheafData.comap_id]
        have w518767 : w027093.w411115 (T.w430183 L₂) j₂ w066055 =
            (w027093.w411115 (T.w430183 L₁) j₁ w213038).comap
              (𝟙 (T.w430183 L₁).scheme) := hpre.symm.trans hcomap.symm
        have w673288 : w718279 (𝟙 (T.w430183 L₁).scheme)
            ((w027093.w411115 (T.w430183 L₁) j₁ w213038).comap
              (𝟙 (T.w430183 L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have w424931 : w095652 (𝟙 T.scheme)
            (w027093.w663906 hres w901071 (T.w430183 L₂) j₂ w066055
              (w027093.w006557 (T.w430183 L₂) j₂ w066055)
              (w027093.w969189 (T.w430183 L₂) j₂ w066055)
              (L (w027093.w410139 (T.w430183 L₂) j₂ w066055)) w658671).v751272
            (w027093.w663906 hres w901071 (T.w430183 L₁) j₁ w213038
              (w027093.w006557 (T.w430183 L₁) j₁ w213038)
              (w027093.w969189 (T.w430183 L₁) j₁ w213038)
              (L (w027093.w410139 (T.w430183 L₁) j₁ w213038)) w668570).v751272 :=
          w828552.w205893 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((w027093.w366125 hbc (T.w430183 L₁) j₁ w213038
              (w027093.w006557 (T.w430183 L₁) j₁ w213038)
              (w027093.w969189 (T.w430183 L₁) j₁ w213038) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ w668570 w658671
            (w095652.w673309
              (A := w027093.w410139 (T.w430183 L₂) j₂ w066055)
              (B := w027093.w410139 (T.w430183 L₁) j₁ w213038) _ _ _
              (w027093.w762414 hres w828552 n L O hL hbc w800729
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq w550553 hV₁ hdim hO w634891 hcs hV₂ hdim hO w634891 hcs w641926))
        have hfin : w095652 (𝟙 T.scheme)
            (w389887.w705578 (w027093.w411115 (T.w430183 L₂) j₂ w066055) hb₂
              (w027093.w663906 hres w901071 (T.w430183 L₂) j₂
                w066055 (w027093.w006557 (T.w430183 L₂) j₂ w066055)
                (w027093.w969189 (T.w430183 L₂) j₂ w066055)
                (L (w027093.w410139 (T.w430183 L₂) j₂ w066055)) w658671)).v751272
            (w389887.w705578 (w027093.w411115 (T.w430183 L₁) j₁ w213038) hb₁
              (w027093.w663906 hres w901071 (T.w430183 L₁) j₁
                w213038 (w027093.w006557 (T.w430183 L₁) j₁ w213038)
                (w027093.w969189 (T.w430183 L₁) j₁ w213038)
                (L (w027093.w410139 (T.w430183 L₁) j₁ w213038)) w668570)).v751272 := by
          rw [w389887.w874011 w518767 hb₂ w673288
            (w027093.w663906 hres w901071 (T.w430183 L₂) j₂ w066055
              (w027093.w006557 (T.w430183 L₂) j₂ w066055)
              (w027093.w969189 (T.w430183 L₂) j₂ w066055)
              (L (w027093.w410139 (T.w430183 L₂) j₂ w066055)) w658671)]
          exact w095652.w705578 w424931 _ hb₁ w673288
        rw [he₁, he₂]
        simp only [w389887.w053695]
        exact hfin
  · have w629137 : w185976 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact w095652.w991559 _ _ _
      (w527343 hres n L j₂ (T.w430183 L₂) hV₂ hdim hO w634891
        hj₂ w629137)
      (w527343 hres n L j₁ (T.w430183 L₁) hV₁ hdim hO w634891
        hj₁ w629137)

theorem w153322
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w800729 : w027093.w041423.{u})
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (w353262 : ∀ (j : ℕ) (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w027093.w057400 hres L j T hV hj) :
    w027093.w569972 hres n L :=
  ⟨fun T hV hdim hO w634891 L₁ L₂ j₁ hj₁ j₂ hj₂ heq w550553 hV₁ hV₂ =>
    w353877 hres w828552 hbc w800729 n L O hL w353262 T hV hdim hO w634891
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq w550553 hV₁ hV₂⟩

theorem w239488
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u}) (w800729 : w027093.w041423.{u})
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (w353262 : ∀ (j : ℕ) (T : w933046.{u}) (hV : T.v225906) (hj : j < T.boundary.length),
      T.dim ≤ n → T.w498137 → T.w634298 hV.w921582 →
      (w185976 T.ideal T.mult).Nonempty → w027093.w057400 hres L j T hV hj) :
    w516871 (fun d => d ≤ n) fun j => (w605563 hres).w645358 L j :=
  w027093.w299394 hres n L
    (w153322 hres w828552 hbc w800729 n L O hL w353262)

end w947660

end
