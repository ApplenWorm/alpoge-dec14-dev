import Mathlib
import R.M25534
import R.M61719
import R.M29553
import R.M91027
import R.M49707
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M28606
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w131387 (hres : w818840.{u})
    (L : w015599.{u}) (j : ℕ) (T : w933046.{u}) :
    (w605563 hres).w645358 L j T =
      w027093.v791119 hres w901071 T (fun S _ => L S) j := by
  rw [w696434.w967004]
  rfl

private theorem w758219 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((w896909 f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [w630929, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem w027093.w714426 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (L : w015599.{u}) (j : ℕ) (T : w933046.{u})
    [IsNoetherian T.scheme]
    (hV : T.v225906) (hj : j < T.boundary.length) (hO : T.w498137)
    (hD : T.w634298 hV.w921582)
    (hcs : w185976 T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (w027093.w411115 T j hj = ⊤ ∧
        ∃ hpr : (w519411.w673309
            (L (w027093.w838976 T j hj))).tow389887.w467916,
          ∃ w276816 : (w027093.w663906 hres w901071 T j hj
                (w027093.w411859 T) (w027093.w207566 T)
                (L (w027093.w838976 T j hj)) hpr).w817765
              T.w011900 T.ideal T.mult T.boundary,
            ∀ w062960 : (w027093.w663906 hres w901071 T j hj
                (w027093.w411859 T) (w027093.w207566 T)
                (L (w027093.w838976 T j hj)) hpr).w817765
              T.w011900 T.ideal T.mult T.boundary,
              w027093.v791119 hres w901071 T (fun S _ => L S) j =
                ((w027093.w663906 hres w901071 T j hj
                    (w027093.w411859 T) (w027093.w207566 T)
                    (L (w027093.w838976 T j hj)) hpr).w796055
                  T.w011900 T.ideal T.mult T.boundary w062960).w134221) ∨
      (w027093.w411115 T j hj ≠ ⊤ ∧
        ∃ hb : w718279 (𝟙 T.scheme) (w027093.w411115 T j hj),
          ∃ hpr : (w519411.w673309
              (L (w027093.w410139 T j hj))).tow389887.w467916,
            ∃ w276816 : (w389887.w705578 (w027093.w411115 T j hj) hb
                (w027093.w663906 hres w901071 T j hj
                  (w027093.w006557 T j hj) (w027093.w969189 T j hj)
                  (L (w027093.w410139 T j hj)) hpr)).w817765
                T.w011900 T.ideal T.mult T.boundary,
              ∀ w062960 : (w389887.w705578 (w027093.w411115 T j hj) hb
                (w027093.w663906 hres w901071 T j hj
                  (w027093.w006557 T j hj) (w027093.w969189 T j hj)
                  (L (w027093.w410139 T j hj)) hpr)).w817765
                T.w011900 T.ideal T.mult T.boundary,
                w027093.v791119 hres w901071 T (fun S _ => L S) j =
                  ((w389887.w705578 (w027093.w411115 T j hj) hb
                      (w027093.w663906 hres w901071 T j hj
                        (w027093.w006557 T j hj)
                        (w027093.w969189 T j hj)
                        (L (w027093.w410139 T j hj)) hpr)).w796055
                    T.w011900 T.ideal T.mult T.boundary w062960).w134221) := by
  have w405342 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases w512847 : w027093.w411115 T j hj = ⊤
  · have hvalid := w828552.w817081 T hV hO hD j hj w512847
    have hpr : (w519411.w673309
        (L (w027093.w838976 T j hj))).tow389887.w467916 :=
      w828552.w524978 (w027093.w838976 T j hj) hvalid hvalid.one_le_mult
        (L (w027093.w838976 T j hj))
    refine Or.inl ⟨w512847, hpr,
      w828552.w325045 T hV hO hD j hj w512847 hvalid
        (L (w027093.w838976 T j hj)) hpr, ?_⟩
    intro w062960
    exact w027093.w866883 hres
      w901071 T (fun S _ => L S) j hj hcs w512847
      ⟨w828552.w206568 T hV w405342 j hj (w027093.w411859 T)
        (w027093.w207566 T), inferInstance⟩ hpr w062960
  · have hb := w828552.w705145 T hV j hj
    have hvalid := w828552.w550687 T hV hO hD j hj w512847
    have hpr : (w519411.w673309
        (L (w027093.w410139 T j hj))).tow389887.w467916 :=
      w828552.w524978 (w027093.w410139 T j hj) hvalid hvalid.one_le_mult
        (L (w027093.w410139 T j hj))
    refine Or.inr ⟨w512847, hb, hpr,
      w828552.w905935 T hV hO hD j hj w512847 hb hvalid
        (L (w027093.w410139 T j hj)) hpr, ?_⟩
    intro w062960
    exact w027093.w702528 hres
      w901071 T (fun S _ => L S) j hj hcs w512847 hb
      ⟨w828552.w206568 T hV w405342 j hj (w027093.w006557 T j hj)
        (w027093.w969189 T j hj), inferInstance⟩ hpr w062960

theorem w027093.w086230 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length) :
    ∀ i < (w027093.v791119 hres w901071 T
        (fun S _ => L S) j).length,
      (((w027093.v791119 hres w901071 T
          (fun S _ => L S) j).center i).support :
        Set ↥((w027093.v791119 hres w901071 T
          (fun S _ => L S) j).v482225 i)).Nonempty := by
  have := w027093.w298381 T hV
  by_cases hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [w027093.w506201 hres w901071 T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [w201630] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have w405342 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases w027093.w714426 hres w828552 L j T hV hj hO hD hcs with
      ⟨w512847, hpr, w062960, heq⟩ | ⟨w512847, hb, hpr, w062960, heq⟩
    · have hvalid := w828552.w817081 T hV hO hD j hj w512847
      have w225579 : (w027093.w838976 T j hj).dim < n :=
        lt_of_lt_of_le (w828552.w206568 T hV w405342 j hj
          (w027093.w411859 T) (w027093.w207566 T)) hdim
      have hlen : (w027093.w663906 hres w901071 T j hj
          (w027093.w411859 T) (w027093.w207566 T)
          (L (w027093.w838976 T j hj)) hpr).length
          = (L (w027093.w838976 T j hj)).length := by
        have h := w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          hres w901071 hpr
        calc (w027093.w663906 hres w901071 T j hj
              (w027093.w411859 T) (w027093.w207566 T)
              (L (w027093.w838976 T j hj)) hpr).length
            = (w519411.w673309
                (L (w027093.w838976 T j hj))).tow389887.length := h
          _ = (L (w027093.w838976 T j hj)).length :=
              w519411.w661809 _
      rw [heq w062960]
      intro i hi
      rw [w519411.w610928, w389887.w814837, hlen] at hi
      have w221870 : (w027093.w663906 hres w901071 T j hj
            (w027093.w411859 T) (w027093.w207566 T)
            (L (w027093.w838976 T j hj)) hpr).center i
          = w896909 (w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
              (w519411.w673309
                (L (w027093.w838976 T j hj))).tow389887
              hres w901071 hpr i)
            ((L (w027093.w838976 T j hj)).center i) := by
        have h := w546611 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          hres w901071 hpr i
        simp only [w519411.w683304] at h
        exact h
      simp only [w519411.w502449, w389887.w802168, w221870]
      exact w758219 _
        (w007384 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          hres w901071 hpr i) _
        (hL.center_nonempty (w027093.w838976 T j hj) hvalid w225579 i hi)
    · have hvalid := w828552.w550687 T hV hO hD j hj w512847
      have w225579 : (w027093.w410139 T j hj).dim < n :=
        lt_of_lt_of_le (w828552.w206568 T hV w405342 j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj)) hdim
      have hlen : (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj)
          (L (w027093.w410139 T j hj)) hpr).length
          = (L (w027093.w410139 T j hj)).length := by
        have h := w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w410139 T j hj))).tow389887
          hres w901071 hpr
        calc (w027093.w663906 hres w901071 T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj)
              (L (w027093.w410139 T j hj)) hpr).length
            = (w519411.w673309
                (L (w027093.w410139 T j hj))).tow389887.length := h
          _ = (L (w027093.w410139 T j hj)).length :=
              w519411.w661809 _
      rw [heq w062960]
      intro i hi
      rw [w519411.w610928, w389887.w814837,
        w389887.w357920, hlen] at hi
      simp only [w519411.w502449, w389887.w802168]
      cases i with
      | zero =>
        rw [w389887.w017171]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact w512847 ((Scheme.IdealSheafData.w241542 _).mpr hE)
      | succ k =>
        rw [w389887.w004547]
        have hk : k < (L (w027093.w410139 T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have w221870 : (w027093.w663906 hres w901071 T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj)
              (L (w027093.w410139 T j hj)) hpr).center k
            = w896909 (w376695 (T.boundary.get ⟨j, hj⟩).subschemeι
                (w519411.w673309
                  (L (w027093.w410139 T j hj))).tow389887
                hres w901071 hpr k)
              ((L (w027093.w410139 T j hj)).center k) := by
          have h := w546611 (T.boundary.get ⟨j, hj⟩).subschemeι
            (w519411.w673309 (L (w027093.w410139 T j hj))).tow389887
            hres w901071 hpr k
          simp only [w519411.w683304] at h
          exact h
        rw [w221870]
        exact w758219 _
          (w007384 (T.boundary.get ⟨j, hj⟩).subschemeι
            (w519411.w673309 (L (w027093.w410139 T j hj))).tow389887
            hres w901071 hpr k) _
          (hL.center_nonempty (w027093.w410139 T j hj) hvalid w225579 k hk)

theorem w027093.w827575 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L : w015599.{u}) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (w131722 : T.dim ≤ n) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length) :
    ∀ i ≤ (w027093.v791119 hres w901071 T (fun S _ => L S) j).length,
      ∀ x : ↥((w027093.v791119 hres w901071 T
          (fun S _ => L S) j).v482225 i),
        w900427 ((w027093.v791119 hres w901071 T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := w027093.w298381 T hV
  by_cases hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [w027093.w506201 hres w901071 T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [w201630] at hi
    have w802658 : i = 0 := Nat.le_zero.mp hi
    subst w802658
    have w759487 : (w035775 T.w011900 T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [w570236.w263128]
      exact Scheme.IdealSheafData.comap_id _
    rw [w759487]
    exact (T.w078772.mp hO) x
  · rcases w027093.w714426 hres w828552 L j T hV hj hO hD hcs with
      ⟨w512847, hpr, w062960, heq⟩ | ⟨w512847, hb, hpr, w062960, heq⟩
    · have hvalid := w828552.w817081 T hV hO hD j hj w512847
      have hlen : (w027093.w663906 hres w901071 T j hj
          (w027093.w411859 T) (w027093.w207566 T)
          (L (w027093.w838976 T j hj)) hpr).length
          = (L (w027093.w838976 T j hj)).length := by
        have h := w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w838976 T j hj))).tow389887
          hres w901071 hpr
        calc (w027093.w663906 hres w901071 T j hj
              (w027093.w411859 T) (w027093.w207566 T)
              (L (w027093.w838976 T j hj)) hpr).length
            = (w519411.w673309
                (L (w027093.w838976 T j hj))).tow389887.length := h
          _ = (L (w027093.w838976 T j hj)).length :=
              w519411.w661809 _
      rw [heq w062960]
      intro i hi x
      rw [w519411.w610928, w389887.w814837, hlen] at hi
      simp only [w519411.w510445, w389887.w856011]
      exact w828552.w345510 T hV hO hD j hj w512847 hvalid
        (L (w027093.w838976 T j hj)) hpr i hi x
    · have hvalid := w828552.w550687 T hV hO hD j hj w512847
      have hlen : (w027093.w663906 hres w901071 T j hj
          (w027093.w006557 T j hj) (w027093.w969189 T j hj)
          (L (w027093.w410139 T j hj)) hpr).length
          = (L (w027093.w410139 T j hj)).length := by
        have h := w963059 (T.boundary.get ⟨j, hj⟩).subschemeι
          (w519411.w673309 (L (w027093.w410139 T j hj))).tow389887
          hres w901071 hpr
        calc (w027093.w663906 hres w901071 T j hj
              (w027093.w006557 T j hj) (w027093.w969189 T j hj)
              (L (w027093.w410139 T j hj)) hpr).length
            = (w519411.w673309
                (L (w027093.w410139 T j hj))).tow389887.length := h
          _ = (L (w027093.w410139 T j hj)).length :=
              w519411.w661809 _
      rw [heq w062960]
      intro i hi x
      rw [w519411.w610928, w389887.w814837,
        w389887.w357920, hlen] at hi
      simp only [w519411.w510445, w389887.w856011]
      exact w828552.w676025 T hV hO hD j hj w512847 hb hvalid
        (L (w027093.w410139 T j hj)) hpr i hi x

theorem w527343 (hres : w818840.{u})
    (n : ℕ) (L : w015599.{u}) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
    (w526477 : T.w634298 hV.w921582) (hj : j < T.boundary.length)
    (hcs : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((w605563 hres).w645358 L j T).length = 0 := by
  rw [w131387,
    w027093.w506201 hres w901071 T
      (fun S _ => L S) j hj hcs]
  exact w201630 T.w011900 T.ideal T.mult T.boundary

theorem w900228 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length) :
    ∀ i < ((w605563 hres).w645358 L j T).length,
      ((((w605563 hres).w645358 L j T).center i).support :
        Set ↥(((w605563 hres).w645358 L j T).v482225 i)).Nonempty := by
  rw [w131387]
  exact w027093.w086230 hres w828552 n L O hL j T hV hdim hO hD hj

theorem w140612 (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L : w015599.{u}) (j : ℕ) (T : w933046.{u})
    (hV : T.v225906) (hdim : T.dim ≤ n) (hO : T.w498137)
    (hD : T.w634298 hV.w921582) (hj : j < T.boundary.length) :
    ∀ i ≤ ((w605563 hres).w645358 L j T).length,
      ∀ x : ↥(((w605563 hres).w645358 L j T).v482225 i),
        w900427 (((w605563 hres).w645358 L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [w131387]
  exact w027093.w827575 hres w828552 n L j T hV hdim hO hD hj

end w947660

end
