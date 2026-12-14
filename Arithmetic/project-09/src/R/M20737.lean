import Mathlib
import R.M25534
import R.M97060
import R.M10459
import R.M91027
import R.M48496
import R.M10244
import R.M51575
import R.M76172
import R.M17238
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w479535 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (w376695 ι s hres hno w362383 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (w146290 ι s hres hno w362383).isoZero.hom := by
  have h1 : w376695 ι s hres hno w362383 0 = s.isoZero.hom ≫ ι :=
    w817233 ι s hres hno w362383
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (w146290 ι s hres hno w362383).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [w498602]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem w605962 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ w268762 : j < ((w146290 ι s hres hno w362383).w512112 E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (w376695 ι s hres hno w362383 t) =
          ((w146290 ι s hres hno w362383).w512112 E t).get ⟨j, w268762⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ w268762
      simp only [List.get_eq_getElem] at hE ⊢
      rw [w479535]
      simp only [w389887.w388749, List.getElem_map, hE]
  | succ n ih =>
      intro hn w268762
      have hn' : n < s.length := hn
      have hjn : j < ((w146290 ι s hres hno w362383).w512112 E n).length := by
        rw [w389887.w190400]; omega
      rw [w149782 ι s hres hno w362383 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, w389887.w107889]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem w572459 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : w389887 S) (hres : w818840.{u})
    (hno : w662383.{u})
    (w362383 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (w268762 : j < ((w146290 ι s hres hno w362383).w512112 E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (w376695 ι s hres hno w362383 t) =
      ((w146290 ι s hres hno w362383).w512112 E t).get ⟨j, w268762⟩ :=
  w605962 ι s hres hno w362383 E j hj hE t ht w268762

namespace w027093

variable (hres : w818840.{u}) (hno : w662383.{u})

theorem w863062 (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (w448227 hres hno T j hj s hpr w062960).isoZero.hom := by
  have h0 := w479535 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem w384252 (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (w119922 hres hno T j hj hb s hpr w062960).isoZero.hom).comap
        ((w119922 hres hno T j hj hb s hpr w062960).w058096 0) := by
  have h0 := w479535 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (w119922 hres hno T j hj hb s hpr w062960).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (w119922 hres hno T j hj hb s hpr w062960).w058096 0
      = (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 s).tow389887 hres hno hpr).isoZero.hom := by
    rw [w519411.w717568, w389887.w546195,
      w389887.w991095]
    exact rfl
  rw [hA, hB]
  exact h0

theorem w896740 (T : w933046.{u}) (hV : T.v225906)
    (w094626 : T.w498137) (w326369 : T.w634298 hV.w921582)
    (j : ℕ) (hj : j < T.boundary.length) (w965360 : w411115 T j hj = ⊤)
    (w616002 : (w838976 T j hj).v225906)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (w838976 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).w817765
      T.w011900 T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    w208929 ((w448227 hres hno T j hj s hpr w062960).w468724 t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (w217601 hres hno T j hj (w411859 T) (w207566 T) s hpr t)) := by
  have w268762 : j < ((w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr).w512112 T.boundary t).length := by
    rw [w389887.w190400]; omega
  have htS : t ≤ (w519411.w673309 s).tow389887.length := by
    rw [w519411.w661809]; exact ht
  have w441061 : AlgebraicGeometry.Scheme.Hom.ker
      (w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr t) =
      ((w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr).w512112 T.boundary t).get
          ⟨j, w268762⟩ :=
    w572459 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS w268762
  have w700477 : (w448227 hres hno T j hj s hpr w062960).boundary t =
      (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr).w512112 T.boundary t := by
    rw [w519411.w059440, w389887.w660008]
    exact rfl
  have w618899 : (w663906 hres hno T j hj (w411859 T) (w207566 T) s hpr).length =
      s.tow129261.length := by
    have hh := w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr
    rw [w519411.w661809] at hh
    exact hh
  have w121665 : t ≤ (w448227 hres hno T j hj s hpr w062960).tow129261.length := by
    rw [w519411.w610928, w389887.w814837, w618899]
    exact ht
  have w937731 := w570236.w958992 w653086 hV
    (w448227 hres hno T j hj s hpr w062960) t w121665
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr t) ∈
      (w146290 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr).w512112 T.boundary t := by
    rw [w441061]
    exact List.getElem_mem _
  have w362322 : AlgebraicGeometry.Scheme.Hom.ker
      (w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr t) ∈
      (w448227 hres hno T j hj s hpr w062960).boundary t := by
    rw [w700477]
    exact key
  exact ((w992416 _ _).mp w937731).1 _ w362322

end w027093

end w947660

end
